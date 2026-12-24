/* Suits and Tricks: code shared by every game table.
   Each game page defines GAME (its settings and hooks) before this file, and its own rules,
   computer players, rendering (renderGame, cardHTML) and coaching (G) after it, then calls startTable(). */

/* ---------- small helpers ---------- */
const $=s=>document.querySelector(s);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const clone=o=>JSON.parse(JSON.stringify(o));
const rnd=()=>Math.random().toString(36).slice(2,10);
let LS={};try{LS=JSON.parse(localStorage.getItem(GAME.storeKey)||'{}')}catch(e){}
const saveLS=()=>{try{localStorage.setItem(GAME.storeKey,JSON.stringify(LS))}catch(e){}};
let toastT;const toast=m=>{const t=$('#toast');t.textContent=m;t.classList.add('on');clearTimeout(toastT);toastT=setTimeout(()=>t.classList.remove('on'),3500)};

/* ---------- scrambling for saved games and backups ----------
   Keeps cards from being readable at a glance in the browser's saved data or in relay traffic.
   It is light scrambling, not real encryption: it stops casual peeking, not a determined expert. */
function zSeed(salt){let h=2166136261;for(const ch of String(salt)+'|suits-and-tricks')h=Math.imul(h^ch.charCodeAt(0),16777619);return h|0||1}
function zMix(s,salt){let x=zSeed(salt),out='';for(let i=0;i<s.length;i++){x^=x<<13;x^=x>>>17;x^=x<<5;out+=String.fromCharCode(s.charCodeAt(i)^(x&255))}return out}
function scramble(obj,salt){return 'z1:'+btoa(zMix(unescape(encodeURIComponent(JSON.stringify(obj))),salt))}
function unscramble(str,salt){try{if(typeof str!=='string'||!str.startsWith('z1:'))return null;return JSON.parse(decodeURIComponent(escape(zMix(atob(str.slice(3)),salt))))}catch(e){return null}}
const lsSalt=()=>GAME.storeKey+'|'+me;
function saveHostState(){LS.hostZ=scramble(S,lsSalt());delete LS.hostState;LS.hostKnown=[...known.keys()];saveLS()}
function loadHostState(){return LS.hostZ?unscramble(LS.hostZ,lsSalt()):(LS.hostState||null)}
function clearHostState(){delete LS.hostZ;delete LS.hostState;delete LS.hostKnown}
const bkMsg=()=>({type:'bk',seq:S.seq,z:scramble(S,TOP+code)});

/* ---------- state, hosting, relay sync (MQTT over secure websockets, no accounts) ---------- */
const BROKERS=['wss://broker.hivemq.com:8884/mqtt','wss://broker.emqx.io:8084/mqtt'];
const TOP=GAME.topic;
let me=LS.cid||(LS.cid='c'+rnd()+rnd());saveLS();
let clients=[],mode=null,code=null,S=null,pendingJoin=false,gotState=false,pingT=null,waitT=null;
let tickSeq=-1,tickT=null,lockSeq=-1,lockAt=0;const seen=new Set(),known=new Map();
/* reliability: a host "heartbeat" proves a table is live, claims its code, and lets a player take over if the host disappears */
let since=0,claimed=true,claimT=null,beatT=null,hostChkT=null,lastBeat=0,backup=null,backupSeq=-1,hostGone=false,claimTries=0;
const online=()=>mode==='host'||mode==='guest';
const isHost=()=>!!S&&mode!=='guest'&&S.hostUid===me;
const mySeat=()=>S?S.seats.findIndex(x=>x&&x.uid===me):-1;
const myName=()=>((nameTyped!=null?nameTyped:($('#nameA').value||$('#nameB').value||LS.name||'')).trim().slice(0,16))||'Player';
let nameTyped=null;/* the name most recently typed in either name box */
const connLine=(m,html)=>{const c=$('#conn');if(html)c.innerHTML=m;else c.textContent=m||'';c.hidden=!m};
const anyUp=()=>clients.some(c=>c.connected);
const cleanId=u=>String(u||'').replace(/[^A-Za-z0-9]/g,'').slice(0,40);
const liveTopic=()=>TOP+code+'/live',bkTopic=()=>TOP+code+'/bk',actTopic=()=>TOP+code+'/act',stTopic=uid=>TOP+code+'/s/'+uid;
function netOpen(subs,onMsg){netClose();
  clients=BROKERS.map(u=>{let c;try{c=mqtt.connect(u,{clientId:GAME.clientPrefix+rnd()+rnd(),clean:true,reconnectPeriod:3000,connectTimeout:10000,keepalive:30})}catch(e){return null}
    c.on('connect',()=>{c.subscribe(subs,{qos:1});status();if(mode==='guest')hello();if(mode==='host')onHostConnect()});
    c.on('message',(t,p)=>{let m;try{m=JSON.parse(p.toString())}catch(e){return}if(m&&typeof m==='object')onMsg(t,m)});
    c.on('close',status);c.on('offline',status);c.on('error',()=>{});return c}).filter(Boolean)}
function pub(topic,obj,retain){const s=obj===null?'':JSON.stringify(obj);for(const c of clients)try{c.publish(topic,s,{qos:1,retain:!!retain})}catch(e){}}
function netClose(){for(const c of clients)try{c.end(true)}catch(e){}clients=[]}
function status(){if(mode==='host'){if(!anyUp())return connLine('Connecting to the game relay…');if(!claimed)return connLine('Opening your table…');
    const now=Date.now(),names=S.seats.filter(p=>p&&p.type==='human'&&p.uid!==me&&now-(known.get(p.uid)||0)<60000).map(p=>p.name);
    connLine(`You're hosting table ${S.code}. ${names.length?'Connected: '+names.join(', ')+'.':'No one else has connected yet.'} Keep this page open.`)}
  else if(mode==='guest'){if(!anyUp())connLine('Connecting to the game relay…');else if(!gotState)connLine('Looking for table '+code+'…');
    else if(hostGone&&mySeat()>=0)connLine(`<span>The host hasn't been heard from in a while. They may have closed the game.</span> <button class="sm" data-a="takeover">Continue as host</button>`,true);
    else connLine('')}}
function redact(s,uid){const c=clone(s),seat=c.seats.findIndex(p=>p&&p.uid===uid);c.hands=c.hands.map((h,i)=>i===seat?h:h.map(()=>'XX'));c.reneges=[];if(GAME.redact)GAME.redact(c,seat);return c}
function sendState(uid){pub(stTopic(uid),{type:'state',s:redact(S,uid)},true)}
function commit(ns){ns.seq=(S?S.seq:0)+1;S=ns;trackHand();render();
  if(mode==='host'){for(const u of known.keys())sendState(u);if(claimed)pub(bkTopic(),bkMsg(),true);saveHostState();status()}
  hostTick()}
function hostTick(){if(!isHost()||tickSeq===S.seq||(mode==='host'&&!claimed))return;tickSeq=S.seq;if(replay&&['handEnd','gameEnd'].includes(S.phase))return;clearTimeout(tickT);const q=S.seq,ph=S.phase;
  const later=(ms,f)=>{tickT=setTimeout(()=>{if(S&&S.seq===q&&isHost())f()},ms)};
  if(GAME.hostTick&&GAME.hostTick(S,later))return;
  if(ph==='drawDealer')later(GAME.drawMs(S),()=>commit(GAME.afterDraw(clone(S))));
  else if(ph==='trickEnd')later(GAME.trickMs||2000,()=>commit(botRenege(S,'trick')||advanceTrick(clone(S))));
  else if(ph==='handEnd'){if(S.settings.renege&&!(S.result&&S.result.renege))later(1000,()=>{const ns=botRenege(S,'hand');if(ns)return commit(ns);tickT=setTimeout(()=>{if(S&&S.seq===q&&isHost())commit(finishHand(clone(S)))},Math.max(500,GAME.resultMs-1000))});
    else later(S.result&&S.result.renege?GAME.renegeResultMs:GAME.resultMs,()=>commit(finishHand(clone(S))))}
  else if(GAME.botPhases.includes(ph)&&S.seats[S.turn]&&S.seats[S.turn].type==='bot')
    later(650+Math.random()*550+(GAME.freshDeal(S)?DEAL_MS:0),()=>{const ns=apply(S,S.turn,botAct(S,S.turn));if(ns)commit(ns)})}
function handleJoin(s0,uid,name,pref){const s=clone(s0);name=String(name||'Player').slice(0,16);
  const cur=s.seats.findIndex(x=>x&&x.uid===uid);
  const ok=i=>i>=0&&i<4&&(s.phase==='lobby'?!s.seats[i]:!!s.seats[i]&&s.seats[i].type==='bot');
  let tgt=-1;if(pref>=0&&ok(pref))tgt=pref;else if(cur<0){const f=[0,1,2,3].find(ok);tgt=f===undefined?-1:f}
  if(tgt<0){if(cur>=0&&s.seats[cur].name!==name){s.seats[cur].name=name;return s}return null}
  if(cur>=0){if(s.phase!=='lobby')return null;s.seats[cur]=null}
  s.seats[tgt]={type:'human',uid,name};log(s,name+' sat down');return s}
function handleLeave(s0,uid){const s=clone(s0),i=s.seats.findIndex(x=>x&&x.uid===uid);if(i<0)return null;
  const n=s.seats[i].name;s.seats[i]=s.phase==='lobby'?null:{type:'bot',name:BOTS[i]};log(s,n+' left'+(s.phase==='lobby'?'':', and a computer took the seat'));return s}
/* host side */
function onHostConnect(){if(claimed||claimT)return;
  /* listen for a short moment: if another live host already owns this code, a new table picks a fresh code and a returning host steps aside */
  claimT=setTimeout(()=>{claimT=null;if(mode!=='host'||claimed)return;claimed=true;if(!since)since=Date.now();beat();clearInterval(beatT);beatT=setInterval(beat,10000);
    pub(bkTopic(),bkMsg(),true);render();status();hostTick();for(const u of known.keys())sendState(u)},2500)}
function beat(){if(mode==='host'&&claimed&&code)pub(liveTopic(),{uid:me,since,t:Date.now()},true)}
function onHostMsg(t,m){if(!S)return;
  if(t===liveTopic()){const uid=cleanId(m.uid);if(!uid||uid===me||Date.now()-(+m.t||0)>45000)return;
    if(!claimed){if(S.phase==='lobby'&&S.seq<=1&&claimTries<6){claimTries++;return switchCode()}return stepDown()}
    if((+m.since||0)<since)stepDown();return}
  if(t!==actTopic())return;const uid=cleanId(m.uid);if(!uid||uid===me)return;
  const isNew=!known.has(uid);known.set(uid,Date.now());
  if(m.type==='hello'){if(isNew||m.need)sendState(uid);status();return}
  if(m.type!=='act'||!m.n||seen.has(m.n))return;seen.add(m.n);const a=m.a||{};let ns=null;
  if(a.t==='join')ns=handleJoin(S,uid,a.name,Number(a.seat));else if(a.t==='leave')ns=handleLeave(S,uid);
  else if(['renege','look'].concat(GAME.anySeqActs||[]).includes(a.t))ns=apply(S,S.seats.findIndex(p=>p&&p.uid===uid),a);
  else if(m.seq===S.seq)ns=apply(S,S.seats.findIndex(p=>p&&p.uid===uid),a);
  if(ns)commit(ns);else sendState(uid)}
function switchCode(){/* the code was already in use: quietly pick another before anyone sees it */
  clearTimeout(claimT);claimT=null;code=genCode();S.code=code;LS.code=code;saveHostState();
  netOpen([actTopic(),liveTopic()],onHostMsg);render();status()}
function stepDown(){/* another device is hosting this table now: rejoin it as a player */
  const c=code;mode=null;clearInterval(beatT);clearTimeout(claimT);clearHostState();saveLS();
  toast('Another player is hosting this table now, so you rejoined as a player.');joinTable(c)}
function hostTable(s,isNew,opts={}){if(typeof mqtt==='undefined'){toast("Couldn't load the connection library. Check your internet and reload.");return}
  closeTable();mode='host';code=s.code;S=s;known.clear();claimTries=0;
  if(!isNew){const nm=myName(),i=S.seats.findIndex(x=>x&&x.type==='human'&&x.uid===me);if(i>=0&&nm!=='Player'&&S.seats[i].name!==nm){S=clone(S);S.seats[i].name=nm}}
  for(const u of(opts.known||(!isNew?LS.hostKnown:null)||[]))known.set(cleanId(u),0);
  claimed=!!opts.takeover;since=opts.takeover?Date.now():0;
  LS.code=code;LS.role='host';saveHostState();render();
  netOpen([actTopic(),liveTopic()],onHostMsg);status();
  if(claimed){beat();beatT=setInterval(beat,10000);hostTick()}
  pingT=setInterval(status,15000)}
function takeOver(){if(mode!=='guest'||!backup||mySeat()<0)return;const s=unscramble(backup,TOP+code);if(!s||!Array.isArray(s.seats)){toast('Could not read the saved game. Ask the host to reopen the page.');return}const c=code,name=nm(s,mySeat());
  const others=s.seats.filter(p=>p&&p.type==='human'&&p.uid!==me).map(p=>p.uid);
  s.hostUid=me;log(s,name+' took over hosting');mode=null;hostTable(s,false,{takeover:true,known:others});commit(clone(s));toast('You\'re the host now. Keep this page open.')}
/* guest side */
function hello(){pub(actTopic(),{type:'hello',uid:me,need:!gotState},false)}
function joinTable(c){if(typeof mqtt==='undefined'){toast("Couldn't load the connection library. Check your internet and reload.");return}
  closeTable();mode='guest';code=c;pendingJoin=true;gotState=false;lastBeat=Date.now();hostGone=false;backup=null;backupSeq=-1;LS.code=c;LS.role='guest';saveLS();render();
  netOpen([stTopic(me),liveTopic(),bkTopic()],(t,m)=>{
    if(t===liveTopic()){if(Date.now()-(+m.t||0)<45000)lastBeat=Date.now();return}
    if(t===bkTopic()){if(typeof m.z==='string'&&(+m.seq||0)>=backupSeq){backup=m.z;backupSeq=+m.seq||0}return}
    if(m.type==='bye'){toast('The host closed the table.');return goHome()}
    if(m.type!=='state'||!m.s||!Array.isArray(m.s.seats))return;
    lastBeat=Date.now();if(S&&m.s.seq<S.seq)return;lockSeq=-1;gotState=true;clearTimeout(waitT);S=m.s;render();status();
    if(pendingJoin){pendingJoin=false;if(mySeat()<0)sendAct({t:'join',name:myName(),seat:-1})}});
  status();pingT=setInterval(hello,20000);hostChkT=setInterval(checkHost,5000);waitT=setTimeout(()=>{if(mode==='guest'&&!gotState)connLine(anyUp()?`Can't find table ${c} yet. Check the code, and make sure the host has the page open. Still trying…`:"Can't reach the game relay. Check your internet connection. Still trying…")},12000)}
function checkHost(){if(mode!=='guest')return;const gone=gotState&&anyUp()&&Date.now()-lastBeat>35000&&!!backup;if(gone!==hostGone){hostGone=gone;status()}}
function sendAct(a){if(!S)return;
  if(isHost()){let ns=null;if(a.t==='join')ns=handleJoin(S,me,a.name,a.seat);else if(a.t==='leave')ns=handleLeave(S,me);else ns=apply(S,mySeat(),a);if(ns)commit(ns);return}
  if(mode!=='guest')return;if(!anyUp())toast('Reconnecting… your move will go through when the connection is back.');
  lockSeq=S.seq;lockAt=Date.now();render();setTimeout(render,6100);
  pub(actTopic(),{type:'act',uid:me,n:rnd()+rnd(),seq:S.seq,a},false)}
function closeTable(){replay=null;realS=null;hist=null;lastHand=null;toolsHTMLCache='';coachHTMLCache='';coachNote=null;pendingRenege=null;
  clearTimeout(tickT);clearTimeout(waitT);clearTimeout(claimT);claimT=null;clearInterval(pingT);clearInterval(beatT);clearInterval(hostChkT);
  if(mode==='host'&&code&&claimed){for(const u of known.keys()){pub(stTopic(u),{type:'bye'},false);pub(stTopic(u),null,true)}pub(liveTopic(),null,true);pub(bkTopic(),null,true)}
  const cs=clients;clients=[];setTimeout(()=>{for(const c of cs)try{c.end()}catch(e){}},400);
  known.clear();S=null;tickSeq=-1;backup=null;backupSeq=-1;hostGone=false;connLine('')}
function goHome(){closeTable();mode=null;code=null;delete LS.code;delete LS.role;clearHostState();saveLS();render()}
const genCode=()=>Array.from({length:4},()=>'ABCDEFGHJKLMNPQRSTUVWXYZ'[Math.floor(Math.random()*24)]).join('');
function remember(){LS.name=myName();saveLS()}
function newTableState(seats){return GAME.newState({code:genCode(),hostUid:me,phase:'lobby',seq:1,settings:GAME.settings(),seats,log:[]})}
function createTable(){remember();hostTable(newTableState([{type:'human',uid:me,name:myName()},null,null,null]),true)}
function joinFromForm(){remember();const c=$('#codeIn').value.trim().toUpperCase();if(!/^[A-Z]{4}$/.test(c)){toast('Enter the 4-letter table code.');return}joinTable(c)}
function solo(){remember();closeTable();mode='local';code=null;
  S=newTableState([{type:'human',uid:me,name:myName()},{type:'bot',name:BOTS[1]},{type:'bot',name:BOTS[2]},{type:'bot',name:BOTS[3]}]);S.code='';S.seq=0;startGame()}
function startGame(){const s=clone(S);s.seats=s.seats.map((p,i)=>p||{type:'bot',name:BOTS[i]});s.hand=0;s.log=[];commit(GAME.startGame(s))}
const inviteLink=()=>location.href.split('#')[0]+'#'+(S?S.code:'');

/* ---------- keep the screen awake while a table is open ---------- */
let wakeLock=null;
async function keepAwake(on){try{if(on&&!wakeLock&&navigator.wakeLock&&document.visibilityState==='visible'){wakeLock=await navigator.wakeLock.request('screen');wakeLock.addEventListener('release',()=>{wakeLock=null})}
  else if(!on&&wakeLock){const w=wakeLock;wakeLock=null;await w.release()}}catch(e){}}
document.addEventListener('visibilitychange',()=>{if(document.visibilityState==='visible')keepAwake(!!S)});

/* ---------- shared view helpers ---------- */
const view=()=>{const m=mySeat();return m>=0?m:0};
const teamName=t=>{const m=mySeat();if(m>=0)return t===m%2?'Your team':'Opponents';return nm(S,t)+' & '+nm(S,t+2)};
function render(){const v=!S?'home':S.phase==='lobby'?'lobby':'game';
  for(const id of['home','lobby','game'])$('#'+id).hidden=id!==v;
  if(v==='lobby')renderLobby();else if(v==='game')renderGame();keepAwake(!!S)}
function renderLobby(){const m=mySeat(),T=GAME.teams!==false;$('#lcode').textContent=mode==='host'&&!claimed?'····':S.code;
  $('#lsettings').textContent=`${GAME.lobbyRules(S.settings)} ${(LEVELS[S.settings.level]||'Normal')} computer players.${T?' Seats 1 and 3 are partners, and so are seats 2 and 4.':''} Send friends the code or the invite link.`;
  $('#lseats').innerHTML=[0,1,2,3].map(i=>{const p=S.seats[i];
    return `<div class="lseat" style="grid-area:s${i}"><small>Seat ${i+1}${T?' · Team '+(i%2+1):''}</small><strong>${p?esc(p.name)+(p.uid===me?' (you)':''):'Open'}</strong><em>${p?(p.uid===S.hostUid?'Host':'Ready'):'A computer plays here if no one sits'}</em>${!p?`<button data-sit="${i}">Sit here</button>`:''}</div>`}).join('')+(T?'<div class="mid">Partners sit<br>across</div>':'');
  $('#lact').innerHTML=(isHost()&&claimed?'<button class="ghost" data-a="copy">Copy invite link</button>':'')+(isHost()?(claimed?`<p>When everyone's seated, start the game. Computer players will take the open seats.</p><button data-a="start">Start game</button>`:'<p>Opening your table…</p>'):m>=0?'<p>Waiting for the host to start the game…</p>':'<p>Choose an open seat to join.</p>')}
function renderTableInfo(){const T=GAME.teams!==false;
  $('#tbl').innerHTML=(GAME.tableRules?`<div><span>${esc(GAME.tableRules(S.settings))}</span></div>`:'')+(online()?`<div><span>Table code <b>${esc(S.code)}</b></span><span class="muted">${isHost()?'You are hosting':'Hosted by '+esc((S.seats.find(p=>p&&p.uid===S.hostUid)||{name:'someone'}).name)}</span></div>`:'<div><span>Practice game on this device</span></div>')+
    S.seats.map((p,i)=>`<div><span>Seat ${i+1}${T?' (team '+(i%2+1)+')':''}: ${esc(p?p.name:'—')}${p&&p.type==='bot'?' · computer':''}${p&&p.uid===me?' · you':''}</span>${isHost()&&online()&&p&&p.type==='human'&&p.uid!==me?`<button class="ghost" data-bot="${i}">Swap in a computer</button>`:''}</div>`).join('')+
    `<div class="row"><button class="ghost" data-a="leave">Leave table</button></div>`}

/* ---------- motion and sound ---------- */
const DEAL_STEP=GAME.deal.step,DEAL_MS=GAME.deal.count*DEAL_STEP+700;
const calm=()=>{try{return matchMedia('(prefers-reduced-motion: reduce)').matches}catch(e){return false}};
let soundOn=LS.sound!==false,AC=null,prevTrick=[],dealKey='',dealing=null,turnKey='',endKey='';
function audio(){if(!AC){try{AC=new(window.AudioContext||window.webkitAudioContext)()}catch(e){return null}}if(AC.state==='suspended')AC.resume().catch(()=>{});return AC}
document.addEventListener('pointerdown',()=>{if(soundOn)audio()},{passive:true});
function tone(f,t,d,v=.16){const o=AC.createOscillator(),g=AC.createGain();o.type='sine';o.frequency.value=f;g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(v,t+.012);g.gain.exponentialRampToValueAtTime(.0008,t+d);o.connect(g).connect(AC.destination);o.start(t);o.stop(t+d+.03)}
function snd(kind){if(!soundOn||!AC||AC.state!=='running')return;const t=AC.currentTime;
  try{if(kind==='deal'){const len=.22,buf=AC.createBuffer(1,Math.ceil(AC.sampleRate*len),AC.sampleRate),d=buf.getChannelData(0);
      for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;
      const s=AC.createBufferSource(),f=AC.createBiquadFilter(),g=AC.createGain();s.buffer=buf;f.type='bandpass';f.Q.value=1.1;
      f.frequency.setValueAtTime(500,t);f.frequency.exponentialRampToValueAtTime(1600,t+len*.8);
      g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(.28,t+len*.35);g.gain.exponentialRampToValueAtTime(.001,t+len);
      s.connect(f).connect(g).connect(AC.destination);s.start(t);s.stop(t+len)}
    else if(kind==='card'){const len=.075,buf=AC.createBuffer(1,Math.ceil(AC.sampleRate*len),AC.sampleRate),d=buf.getChannelData(0);
      for(let i=0;i<d.length;i++)d[i]=(Math.random()*2-1)*Math.pow(1-i/d.length,3);
      const s=AC.createBufferSource(),f=AC.createBiquadFilter(),g=AC.createGain();s.buffer=buf;f.type='bandpass';f.frequency.value=1700;f.Q.value=.9;g.gain.value=.55;s.connect(f).connect(g).connect(AC.destination);s.start(t)}
    else if(kind==='turn'){tone(660,t,.14);tone(880,t+.13,.22)}
    else if(kind==='win'){tone(523,t,.14);tone(659,t+.11,.14);tone(784,t+.22,.32)}
    else if(kind==='lose'){tone(392,t,.2,.13);tone(311,t+.18,.36,.13)}}catch(e){}}
function center(r){return{x:r.left+r.width/2,y:r.top+r.height/2}}
function seatBox(seat){const e=document.querySelector(`#felt [data-seat="${seat}"]`);return e?e.getBoundingClientRect():null}
function flyFrom(el,from,delay=0){if(!from||calm()||!el.animate)return;const a=center(from),b=center(el.getBoundingClientRect());
  el.animate([{transform:`translate(${a.x-b.x}px,${a.y-b.y}px) scale(.7) rotate(-10deg)`,opacity:.4},{transform:'none',opacity:1}],{duration:340,delay,easing:'cubic-bezier(.2,.8,.2,1)',fill:'backwards'})}
function flyBack(from,to,i){const L=$('#fly'),c=document.createElement('div');c.className='fcard';L.appendChild(c);
  const a=center(from),b=center(to),w=34,hgt=48;c.style.left=(a.x-w/2)+'px';c.style.top=(a.y-hgt/2)+'px';
  const an=c.animate([{transform:'translate(0,0) rotate(0)'},{transform:`translate(${b.x-a.x+(i-1)*8}px,${b.y-a.y}px) rotate(${(i-1)*8}deg)`}],{duration:300,easing:'cubic-bezier(.3,.7,.3,1)',fill:'forwards'});
  an.onfinish=()=>c.remove();setTimeout(()=>c.remove(),900)}
/* hides cards that have not "arrived" yet while a deal is animating; safe to call after any re-render */
function applyDealMask(m){if(!dealing)return;const done=Date.now()>=dealing.until;
  for(let s=0;s<4;s++){const n=done?99:dealing.got[s];
    const els=s===m?[...document.querySelectorAll('#hand button.card')]:[...document.querySelectorAll(`#felt [data-seat="${s}"] .backs i`)];
    els.forEach((e,i)=>{e.style.visibility=i<n?'':'hidden'})}
  document.querySelectorAll('#felt .upc').forEach(e=>e.style.visibility=done?'':'hidden');
  const mn=document.querySelector('#act .main');if(mn)mn.style.visibility=done?'':'hidden';
  if(done)dealing=null}
function startDeal(m){const d=S.dealer,order=[1,2,3,0].map(i=>(d+i)%4),pk=GAME.deal.packets(order);
  dealing={until:Date.now()+DEAL_MS,got:[0,0,0,0]};applyDealMask(m);
  pk.forEach((p,k)=>setTimeout(()=>{if(!dealing)return;const from=seatBox(d),to=p.s===m?$('#hand').getBoundingClientRect():seatBox(p.s);
    if(from&&to)for(let j=0;j<p.n;j++)flyBack(from,to,p.n===1?1:j);if(k%GAME.deal.soundEvery===0)snd('deal');
    setTimeout(()=>{if(!dealing)return;dealing.got[p.s]+=p.n;applyDealMask(m)},300)},k*DEAL_STEP));
  setTimeout(()=>{if(dealing){dealing.until=0;applyDealMask(m)}},DEAL_MS+50)}
function afterRender(m,oldRects,myTurn){
  showArmed();
  /* new deal */
  const dk=S.code+'|'+S.hand+'|'+S.dealer;
  if(GAME.freshDeal(S)&&dk!==dealKey){dealKey=dk;if(!calm())startDeal(m)}
  else applyDealMask(m);
  if(GAME.dealPhase&&S.phase!==GAME.dealPhase)dealing=null;
  /* cards played to the trick */
  const k=p=>p.seat+':'+p.card,cur=['play','trickEnd'].includes(S.phase)?S.trick:[];
  const fresh=cur.filter(p=>!prevTrick.includes(k(p)));prevTrick=cur.map(k);
  fresh.forEach((p,i)=>{const el=document.querySelector(`#felt [data-tc="${p.seat}"] .card`);if(!el)return;
    flyFrom(el,p.seat===m&&oldRects[p.card]?oldRects[p.card]:seatBox(p.seat),i*120);setTimeout(()=>snd('card'),i*120)});
  /* your turn */
  const tk=S.hand+'|'+S.phase+'|'+S.turn+'|'+(S.trick||[]).length;
  if(myTurn&&tk!==turnKey&&GAME.turnPhases.includes(S.phase))setTimeout(()=>snd('turn'),fresh.length?350:(dealing?DEAL_MS:0));
  turnKey=myTurn?tk:'';
  /* end of a hand */
  if(S.result&&(S.phase==='handEnd'||S.phase==='gameEnd')&&m>=0){const ek=S.hand+'|'+JSON.stringify(S.result)+'|'+S.phase;
    if(ek!==endKey){endKey=ek;snd(GAME.iWonHand(S,m)?'win':'lose')}}}
function setSound(on){soundOn=on;LS.sound=on;saveLS();if(on){audio();setTimeout(()=>snd('turn'),60)}const b=$('#snd');if(b){b.setAttribute('aria-pressed',on);b.querySelector('span').textContent=on?'Sound on':'Sound off'}}

/* ---------- training mode and replay (game rules come from G) ---------- */
let coachNote=null,hintKey='',lastAdvice=null,pendingRenege=null,coachHTMLCache='';
let armed=null;/* the card you tapped once: tap it again to play it */
function showArmed(){const k=S?turnKeyNow():'';document.querySelectorAll('#hand .armed').forEach(b=>b.classList.remove('armed'));
  if(!armed||armed.key!==k)return;const b=document.querySelector(`#hand button[data-card="${armed.card}"]`);if(b)b.classList.add('armed')}
let hist=null,lastHand=null,replay=null,realS=null,replayPick=0,toolsHTMLCache='';
const turnKeyNow=()=>S.hand+'|'+S.phase+'|'+S.turn+'|'+(S.trick||[]).length+'|'+G.trickNo(S);
const coachOn=()=>!!(S&&S.settings&&S.settings.training);
function coachPick(m){const s=clone(S);s.settings.level='hard';try{const a=botAct(s,m);return a}catch(e){return null}}
function trackHand(){if(mode!=='local'||replay||!S||!S.hand)return;
  const k=G.snapKey(S);
  if(k&&k.start&&(!hist||hist.hand!==S.hand))hist={hand:S.hand,snaps:[]};
  if(!hist||hist.hand!==S.hand)return;
  if(k&&!hist.snaps.some(x=>x.label===k.label))hist.snaps.push({label:k.label,s:clone(S)});
  if(S.result&&['handEnd','gameEnd'].includes(S.phase)&&hist.snaps.length){lastHand={hand:S.hand,snaps:hist.snaps,outcome:G.outcome(S)};if(replayPick>=hist.snaps.length)replayPick=0}}
function startReplay(i){if(!lastHand||!lastHand.snaps[i]||mode!=='local')return;const snap=lastHand.snaps[i];
  if(!replay)realS=clone(S);clearTimeout(tickT);tickSeq=-1;
  replay={hand:lastHand.hand,label:snap.label,orig:lastHand.outcome,pick:i};
  S=clone(snap.s);S.seq=(realS.seq||0)+1;dealKey='';prevTrick=[];coachNote=null;hintKey='';render();hostTick()}
function endReplay(){if(!replay)return;clearTimeout(tickT);S=realS;realS=null;replay=null;tickSeq=-1;coachNote=null;hintKey='';
  dealKey=S.code+'|'+S.hand+'|'+S.dealer;prevTrick=['play','trickEnd'].includes(S.phase)?(S.trick||[]).map(p=>p.seat+':'+p.card):[];render();hostTick()}
function replayDoneHTML(){return `<p>Replay finished. This time: ${esc(G.outcome(S))}. Originally: ${esc(replay.orig)}.</p><button data-a="replayAgain">Replay again</button><button class="ghost" data-a="replayBack">Back to the game</button>`}
function renderTools(){const T=$('#tools');if(!T)return;let html='';
  if(mode==='local'){
    if(replay)html=`<p><b>Replay:</b> hand ${replay.hand} from ${esc(replay.label)}. Your real game is paused, and nothing here counts.</p><button class="ghost" data-a="replayBack">Back to the game</button>`;
    else if(lastHand)html=`<label>Replay hand ${lastHand.hand} from <select id="replayFrom">${lastHand.snaps.map((x,i)=>`<option value="${i}" ${i===replayPick?'selected':''}>${esc(x.label)}</option>`).join('')}</select></label><button class="ghost" data-a="replay">Replay</button><small class="muted">Try different choices with the same cards. Your real game waits while you do.</small>`;
    else html='<small class="muted">When a hand finishes, you can replay it here with the same cards and try different choices.</small>'}
  T.hidden=!html;T.classList.toggle('on',!!replay);if(html!==toolsHTMLCache){toolsHTMLCache=html;T.innerHTML=html}}
function evalMyPlay(m){/* compare the card you just played with what the coach would have played */
  if(!lastAdvice||lastAdvice.hand!==S.hand||lastAdvice.done)return;
  const n=G.trickNo(S),pool=(S.trick||[]).map(p=>({p,n})).concat(S.lastTrick?S.lastTrick.cards.map(p=>({p,n:n-1})):[]),hit=pool.find(x=>x.p.seat===m&&x.n===lastAdvice.trickNo),mine=hit&&hit.p;
  if(!mine)return;lastAdvice.done=true;const extra=G.mistake(lastAdvice,mine.card,m);
  if(mine.card===lastAdvice.card)coachNote={key:lastAdvice.key,card:mine.card,html:`<b>Good play.</b> ${G.cardName(mine.card)} is what the coach would play too.${extra?' '+extra:''}`};
  else coachNote={key:lastAdvice.key,card:mine.card,html:`${extra?extra+' ':''}You played ${G.cardName(mine.card)}. The coach would have played <b>${G.cardName(lastAdvice.card)}</b>: ${esc(lastAdvice.reason)}`}}
function renderCoach(m,myTurn){const C=$('#coach');if(!C)return;
  if(!coachOn()||m<0||!S||S.phase==='drawDealer'){C.hidden=true;if(coachHTMLCache){coachHTMLCache='';C.innerHTML=''}return}
  evalMyPlay(m);
  const tk=turnKeyNow(),bidPh=GAME.bidPhases;let adv='';
  if(pendingRenege&&pendingRenege.key===tk)adv=`<b>Careful:</b> ${pendingRenege.text} Tap the card again if you want to play it anyway.`;
  else if(myTurn&&bidPh.includes(S.phase))adv=G.bidAdvice(m);
  else if(myTurn&&['play','discard'].includes(S.phase)){/* think once per turn, so the highlighted card and the hint text always agree */
    const a=lastAdvice&&lastAdvice.key===tk?{card:lastAdvice.card}:coachPick(m);
    if(a&&a.card){if(!lastAdvice||lastAdvice.key!==tk)lastAdvice={key:tk,hand:S.hand,card:a.card,reason:G.reason(S,m,a.card),trick:clone(S.trick||[]),trickNo:G.trickNo(S),phase:S.phase,done:S.phase==='discard'};
      adv=hintKey===tk?`<b>Hint:</b> ${S.phase==='discard'?'discard':'play'} ${G.cardName(lastAdvice.card)}. ${esc(lastAdvice.reason)}`:`<button class="ghost sm" data-a="hint">Show a hint</button><span class="muted">${coachNote&&coachNote.html?'':'Think it through, then check the coach if you want.'}</span>`}}
  if(coachNote&&coachNote.card&&!(S.trick||[]).some(p=>p.seat===m&&p.card===coachNote.card))coachNote=null;
  const note=coachNote&&!(myTurn&&bidPh.includes(S.phase))?`<p class="note">${coachNote.html}</p>`:'';
  if(!adv&&!note)adv=`<b>Tip:</b> ${esc(G.tips[(S.hand*3+G.trickNo(S))%G.tips.length])}`;
  const html=`<div class="lad">${G.ladder(m)}</div>${note}${adv?`<p class="adv">${adv}</p>`:''}`;
  C.hidden=false;if(html!==coachHTMLCache){coachHTMLCache=html;C.innerHTML=html}
  if(hintKey===tk&&lastAdvice&&lastAdvice.key===tk){const b=document.querySelector(`#hand [data-card="${lastAdvice.card}"]`);if(b)b.classList.add('hint')}}
/* training mode warns before a renege instead of letting you get caught */
function renegeCheck(card){if(!coachOn()||!S||S.phase!=='play')return true;const m=mySeat();if(m<0||S.turn!==m||G.isLegal(S,m,card))return true;
  const tk=turnKeyNow();if(pendingRenege&&pendingRenege.key===tk&&pendingRenege.card===card){pendingRenege=null;return true}
  pendingRenege={key:tk,card,text:G.renegeText(S,m,card)};render();return false}

/* ---------- buttons and start-up ---------- */
document.addEventListener('click',e=>{const b=e.target.closest('button');if(!b||b.disabled)return;const d=b.dataset;
  if(b.id==='snd')return setSound(!soundOn);if(b.id==='create')return createTable();if(b.id==='solo')return solo();if(b.id==='join')return joinFromForm();
  if(d.sit)return sendAct({t:'join',name:myName(),seat:+d.sit});
  if(d.card){const a=GAME.cardAct?GAME.cardAct(d.card):{t:'play',card:d.card};if(!a)return;
    if((a.t==='play'||a.t==='discard')&&S&&S.turn===mySeat()){const k=turnKeyNow();
      if(!armed||armed.key!==k||armed.card!==d.card){armed={key:k,card:d.card};showArmed();return}}
    armed=null;if(!renegeCheck(d.card))return;sendAct(a);return}
  if(d.bot){const p=S.seats[+d.bot];if(p){const ns=handleLeave(S,p.uid);if(ns)commit(ns)}return}
  if(GAME.onClick&&GAME.onClick(b,d))return;
  switch(d.a){case'renege':return sendAct({t:'renege'});case'hint':hintKey=turnKeyNow();return render();case'replay':return startReplay(replayPick);case'replayAgain':return startReplay(replay?replay.pick:0);case'replayBack':return endReplay();
    case'start':return startGame();case'again':return startGame();case'takeSeat':return sendAct({t:'join',name:myName(),seat:-1});case'takeover':return takeOver();
    case'copy':{const l=inviteLink();if(navigator.clipboard)navigator.clipboard.writeText(l).then(()=>toast('Invite link copied'),()=>toast(l));else toast(l);return}
    case'leave':{if(mode==='guest'&&mySeat()>=0)pub(actTopic(),{type:'act',uid:me,n:rnd()+rnd(),seq:S.seq,a:{t:'leave'}},false);return goHome()}}});
document.addEventListener('change',e=>{if(e.target&&e.target.id==='replayFrom')replayPick=+e.target.value});
function startTable(){
  $('#codeIn').addEventListener('keydown',e=>{if(e.key==='Enter')joinFromForm()});
  $('#nameA').value=$('#nameB').value=LS.name||'';setSound(soundOn);
  for(const id of['#nameA','#nameB'])$(id).addEventListener('input',e=>{nameTyped=e.target.value;for(const o of['#nameA','#nameB'])if($(o)!==e.target)$(o).value=e.target.value;LS.name=nameTyped.trim().slice(0,16);saveLS()});
  $('#fan').innerHTML=GAME.fan.map((c,i)=>cardHTML(c).replace('class="card','style="transform:translateX(-50%) rotate('+(i-2)*13+'deg)" class="card')).join('');
  {const h=(location.hash||'').slice(1).toUpperCase();if(/^[A-Z]{4}$/.test(h))$('#codeIn').value=h}
  const ready=typeof mqtt!=='undefined';$('#create').disabled=$('#join').disabled=!ready;
  $('#net').textContent=ready?'No accounts needed. Players connect through a free public relay, and the host\'s device runs the game.':'The connection library did not load, so online tables are off. Check your internet and reload. Solo practice still works.';
  render();
  if(ready&&LS.code){const hs=LS.role==='host'?loadHostState():null;if(hs&&hs.phase!=='gameEnd')hostTable(hs,false);else if(LS.role==='guest')joinTable(LS.code)}}
