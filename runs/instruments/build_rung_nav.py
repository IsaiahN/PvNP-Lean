from pathlib import Path

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

css = """
  .rungbar{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:10px}
  .rungbtn{background:#142239;color:#cfe4f7;border:1px solid #3b6ea8;border-radius:5px;padding:5px 9px;cursor:pointer;font-size:10.5px}
  .rungbtn.sel{outline:2px solid #fff}
  .rg-world{background:#142239;border-color:#6cc6ff;color:#dff1ff}
  .rg-country{background:#3a2a10;border-color:#d8a23a;color:#ffe9bd}
  .rg-located{background:#0d2b30;border-color:#4fd1c5;color:#cffff8}
  .rg-frontier{background:#12321f;border-color:#4fd18b;color:#d6ffe6}
  .rg-keys{background:#3b3012;border-color:#ffd76a;color:#ffeeb8}
  .rungpage{border-left:3px solid #6cc6ff;padding-left:14px;margin-top:10px}
  .rungpath{display:flex;align-items:center;gap:2px;flex-wrap:wrap;background:#0a0f1c;border:1px solid #27405e;border-radius:7px;padding:8px;margin:10px 0}
  .rungpath .arw{color:#93a7bd;font-size:11px}
"""
s = s.replace('</style>', css + '</style>', 1)

s = s.replace(
    '  <button id="b4" onclick="show(\'l4\')">L4 · Node worksheet</button>',
    '  <button id="b4" onclick="show(\'l4\')">L4 · Node worksheet</button>\n'
    '  <button id="b5" onclick="show(\'l5\')">L5 · Ladder rungs 3–15 (path to keys)</button>',
    1)

section = """
<section id="l5">
  <div class="panel">
    <button class="back" onclick="show('l0')">← back to world + cut ladder</button>
    <h2 style="margin:0 0 6px;font-size:17px;color:#e6f0fa">LADDER RUNGS 3–15 — EACH HAS ITS OWN PAGE</h2>
    <p class="note">Colored by group: country/nation (amber), located (cyan), frontier (green), keys (gold). Click a rung or use the path bar. Rungs 3–15 are the route; the X at the end is the keys, ground-decided.</p>
    <div class="rungbar" id="rungbar"></div>
    <div class="rungpath" id="rungpath"></div>
    <div class="rungpage" id="rungpage"></div>
  </div>
</section>

"""
s = s.replace('<script>\nconst FIG = {', section + '<script>\nconst FIG = {', 1)

js = """
var currentRung=3;
function rungGroup(n){
 if(n<=2)return {cls:'rg-world',name:'WORLD / CONTINENT'};
 if(n<=4)return {cls:'rg-country',name:'COUNTRY / NATION'};
 if(n<=8)return {cls:'rg-located',name:'STATE / CITY / ZIP'};
 if(n<=14)return {cls:'rg-frontier',name:'FRONTIER / ROOM'};
 return {cls:'rg-keys',name:'THE KEYS'};
}
function renderRungBar(){
 const bar=document.getElementById('rungbar');bar.textContent='';
 for(var n=3;n<=15;n++){
  var b=s2('button','rungbtn '+rungGroup(n).cls,'RUNG '+n);
  b.onclick=(function(k){return function(){selectRung(k);};})(n);
  bar.appendChild(b);
 }
}
function renderRungPath(n){
 const p=document.getElementById('rungpath');p.textContent='';
 for(var i=1;i<=15;i++){
  var cls=i===n?'rungbtn '+rungGroup(i).cls+' sel':'rungbtn '+rungGroup(i).cls;
  var b=s2('button',cls,String(i));
  if(i<3){b.onclick=function(){show('l0');};}
  else{b.onclick=(function(k){return function(){selectRung(k);};})(i);}
  p.appendChild(b);
  if(i<15)p.appendChild(s2('span','arw',' → '));
 }
 var kb=s2('button','rungbtn rg-keys','X · KEYS');
 kb.onclick=function(){selectRung(15);};p.appendChild(kb);
}
function renderRungPage(n){
 currentRung=n;
 const w=document.getElementById('rungpage');w.textContent='';
 var grp=rungGroup(n);w.className='rungpage '+grp.cls;
 var st=STRATA[n-1], gate=GATES[n-1], keep=KEEPS[n-1], tgt=STRATA_TARGET[n-1];
 w.appendChild(s2('h2','','RUNG '+n+' · '+st.lv.replace(/^\\d+ · /,'')));
 w.appendChild(s2('div','note',grp.name+' — '+st.an));
 const row=(k,v)=>{var d=s2('div','f','');d.appendChild(s2('b','',k));d.appendChild(s2('span','',v));w.appendChild(d);};
 row('OBJECT',st.ob);row('EXCLUDES',st.ex);row('SURVIVES',st.sv);
 row('KEEP',keep);row('GATE',gate[0]);row('RULE',st.ru);
 row('PATH TO KEYS','Rung '+n+' → '+(n<15?'rungs '+(n+1)+'–15 → X (keys, ground-decided)':'X (keys, ground-decided)'));
 renderRungPath(n);
 var nb=s2('button','rungbtn','← PREV');if(n>3)nb.onclick=function(){selectRung(n-1);};w.appendChild(nb);
 var nx=s2('button','rungbtn','NEXT →');if(n<15)nx.onclick=function(){selectRung(n+1);};w.appendChild(nx);
 var z=s2('button','descend','↘ ZOOM TO '+tgt[0].toUpperCase());z.onclick=function(){zoomTo(tgt[0],tgt[1]);};w.appendChild(z);
 if(n===15)w.appendChild(s2('div','pathline','X MARKS THE SPOT — the keys are NOT found. A receipt is required; until then this page is the lineage, not the answer.'));
}
function selectRung(n){
 renderRungBar();
 renderRungPage(n);
 document.getElementById('rungpage').scrollIntoView({behavior:'smooth',block:'start'});
}

"""
s = s.replace('function show(level){', js + 'function show(level){', 1)

s = s.replace(
    "['l0','l1','l2','l3','l4'].forEach(l=>document.getElementById(l).classList.toggle('active',l===level));\n"
    "  ['b0','b1','b2','b3','b4'].forEach((b,i)=>document.getElementById(b).classList.toggle('active',['l0','l1','l2','l3','l4'][i]===level));",
    "['l0','l1','l2','l3','l4','l5'].forEach(l=>document.getElementById(l).classList.toggle('active',l===level));\n"
    "  ['b0','b1','b2','b3','b4','b5'].forEach((b,i)=>document.getElementById(b).classList.toggle('active',['l0','l1','l2','l3','l4','l5'][i]===level));",
    1)
s = s.replace("  if(level==='l3')renderL1();\n", "  if(level==='l3')renderL1();\n  if(level==='l5')selectRung(currentRung);\n", 1)

old_click = "   d.onclick=()=>zoomTo(tgt[0],tgt[1]);"
new_click = "   d.onclick=()=>{if(i>=2){show('l5');selectRung(i+1);}else{zoomTo(tgt[0],tgt[1]);}};"
s = s.replace(old_click, new_click, 1)
s = s.replace("body.appendChild(s2('div','z','ZOOM -> '+tgt[0].toUpperCase()", "body.appendChild(s2('div','z',(i>=2?'OPEN RUNG '+(i+1):'ZOOM -> '+tgt[0].toUpperCase())", 1)

s = s.replace('<svg viewBox="0 0 1100 720" id="s1"></svg>', '<svg viewBox="0 0 1400 925" id="s1"></svg>', 1)
old_end = "    g.addEventListener('click',()=>showNode(n.id));svg.appendChild(g);\n  });\n}"
new_end = "    g.addEventListener('click',()=>showNode(n.id));svg.appendChild(g);\n  });\n  var kids=Array.prototype.slice.call(svg.childNodes);\n  var layer=s('g',{'transform':'scale(1.27 1.28)'});\n  kids.forEach(function(k){layer.appendChild(k);});\n  svg.appendChild(layer);\n}"
s = s.replace(old_end, new_end, 1)

p.write_text(s, encoding='utf-8')
print('built ladder navigator and enlarged frontier')
