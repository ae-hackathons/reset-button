'use strict';
const $ = id=>document.getElementById(id);
let n=4, word='', state, timer, plan='';
for (let i=2;i<=12;i++) $('size').add(new Option(i,i));
$('size').value=n;
function draw(){
  const active=Array.from({length:n},(_,i)=>i).filter(i=>state&(1<<i));
  const done=active.length===1;
  $('live').textContent=active.length+' of '+n+' possible';
  $('rule').textContent='Move '+(n-1)+' to 0, leave the rest';
  $('status').textContent=done?'Reset! Every start is now at '+active[0]:active.length===n?'All starts are possible':'Possible states · '+active.join(', ');
  const step=2*Math.PI/n, radius=137, r=n>9?25:31;
  function pt(a,R=radius){return [250+R*Math.sin(a),180-R*Math.cos(a)]}
  const p=(a,R)=>pt(a,R).join(' ');
  let html='<defs><marker id="tip" viewBox="0 0 10 10" markerWidth="4" markerHeight="4" refX="9" refY="5" orient="auto"><path d="M0,0 L10,5 L0,10Z" fill="#86afff"/></marker></defs>';
  for(let i=0;i<n;i++){
    const t=i*step;
    html+='<path d="M'+p(t+(r+4)/radius)+' A137 137 0 0 1 '+p(t+step-(r+6)/radius)+'" fill="none" stroke="#86afff" stroke-width="3.5" marker-end="url(#tip)"/>';
    const [x,y]=pt(t),on=active.includes(i);
    html+='<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+(on?'#7af2cd':'#102541')+'" stroke="'+(on?'#7af2cd':'#6984a7')+'" stroke-width="2"/><text x="'+x+'" y="'+(y+8)+'" font-family="Arial" font-weight="bold" font-size="24" text-anchor="middle" fill="'+(on?'#102541':'#9db2d1')+'">'+i+'</text>';
  }
  html+='<g text-anchor="middle" font-family="Arial"><text x="250" y="188" font-weight="bold" font-size="56" fill="white">'+word.length+'</text><text x="250" y="218" font-size="15" letter-spacing="2" fill="#b6cbec">'+(word.length===1?'PRESS':'PRESSES')+'</text></g>';
  const svg=document.querySelector('svg');
  svg.innerHTML=html;svg.setAttribute('aria-label','Possible states '+active.join(', ')+'. A moves clockwise. B moves '+(n-1)+' to zero.');
  $('word').innerHTML=word?word.replaceAll('B','<span>B</span>'):'No buttons pressed yet';
  $('word').scrollLeft=$('word').scrollWidth;
  $('count').textContent='YOUR SEQUENCE';
  $('back').disabled=!word;$('clear').disabled=!word&&!timer;
  $('run').textContent=timer?'Pause':word&&word!==plan&&plan.startsWith(word)?'Continue shortest':word?'Replay shortest':'Play shortest reset';
  $('step').disabled=done||!!timer;
  $('best').textContent=done? (word.length===plan.length?'Shortest possible from all starts.':'You used '+(word.length-plan.length)+' extra presses.')+' Best length is '+plan.length+'.':
    'Shortest reset from all starts takes '+plan.length+' presses. '+(word?shortest(n,state).length+' more suffice from here.':'Try B first.');
}
function stop(){clearInterval(timer);timer=null}
function press(a){word+=a;state=move(n,state,a);draw()}
function init(){stop();n=+$('size').value;word='';state=(1<<n)-1;plan=shortest(n,state);draw()}
$('size').onchange=init;
for(const a of ['a','b']) $(a).onclick=()=>{stop();press(a.toUpperCase())};
$('clear').onclick=init;
$('back').onclick=()=>{stop();word=word.slice(0,-1);state=[...word].reduce((s,a)=>move(n,s,a),(1<<n)-1);draw()};
$('step').onclick=()=>{const a=shortest(n,state)[0];if(a)press(a)};
$('run').onclick=()=>{
  if(timer){stop();draw();return}
  if(word!==plan.slice(0,word.length)||word===plan)init();
  timer=setInterval(()=>{const a=plan[word.length];if(word.length+1===plan.length)stop();press(a)},Math.min(550,Math.max(115,9000/plan.length)));
  draw();
};
init();
