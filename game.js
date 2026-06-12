const canvas = document.getElementById('gameCanvas');
const ctx = canvas.getContext('2d');

const EMPTY = null, FLOOR = 'floor', BLOCK = 'block', ENERGY = 'energy';
const DIR_ORDER = ['UP', 'RIGHT', 'DOWN', 'LEFT'];
const DIR_LABEL = { UP: '上', RIGHT: '右', DOWN: '下', LEFT: '左' };
const DIR_VECTOR = { UP:[0,1], DOWN:[0,-1], LEFT:[1,0], RIGHT:[-1,0] };
const SHAPES = {
  I:[[-1,0],[0,0],[1,0],[2,0]], O:[[0,0],[1,0],[0,1],[1,1]],
  T:[[-1,0],[0,0],[1,0],[0,1]], S:[[0,0],[1,0],[-1,1],[0,1]],
  Z:[[-1,0],[0,0],[0,1],[1,1]], J:[[-1,0],[-1,1],[0,0],[1,0]], L:[[-1,0],[0,0],[1,0],[1,1]]
};
const COLORS = {
  river:'#071018', grid:'rgba(148,163,184,.18)', floor:'#a8b3bd', center:'#ffe68a', block:'#8fa6b3', red:'#fb7185',
  path:'#f8fafc', energy1:'#67e8f9', energy2:'#a7f3d0',
  I:'#82d8e8', O:'#d6c87a', T:'#b59ad9', S:'#8fce9e', Z:'#d98f8f', J:'#8ca6e8', L:'#d9aa75'
};

let selectedSize = 41;
let density = 0.012;
let game = null;
let loopId = null;

class Piece {
  constructor(kind, dir, x, y) { this.kind=kind; this.dir=dir; this.blocks=SHAPES[kind].map(p=>[...p]); this.x=x; this.y=y; }
  cells(x=this.x, y=this.y, blocks=this.blocks) { return blocks.map(([bx,by]) => [x+bx, y+by]); }
  rotated() { return this.kind === 'O' ? this.blocks.map(p=>[...p]) : this.blocks.map(([x,y]) => [y, -x]); }
}

class Board {
  constructor(size) {
    this.size=size; this.center=Math.floor(size/2); this.redRadius=Math.floor(size/2)-2;
    this.grid=Array.from({length:size},()=>Array(size).fill(EMPTY));
    this.energy=new Set(); this.grid[this.center][this.center]=FLOOR;
  }
  key(x,y){ return `${x},${y}`; }
  inside(x,y){ return x>=0 && y>=0 && x<this.size && y<this.size; }
  dist(x,y){ return Math.max(Math.abs(x-this.center), Math.abs(y-this.center)); }
  insideRed(x,y){ return this.dist(x,y)<=this.redRadius; }
  canPlace(piece, x=piece.x, y=piece.y, blocks=piece.blocks){
    return piece.cells(x,y,blocks).every(([cx,cy]) => this.inside(cx,cy) && this.grid[cy][cx]===EMPTY);
  }
  lock(piece){ for(const [x,y] of piece.cells()) if(this.inside(x,y)) this.grid[y][x]=BLOCK; }
  pieceOutsideRed(piece){ return piece.cells().some(([x,y]) => this.dist(x,y)>this.redRadius); }
  findPath(){
    const start=[this.center,this.center], q=[start], parent=new Map(); parent.set(this.key(...start), null);
    for(let qi=0; qi<q.length; qi++){
      const [x,y]=q[qi];
      if(this.energy.has(this.key(x,y))) return this.rebuild(parent, [x,y]);
      for(const [dx,dy] of [[1,0],[-1,0],[0,1],[0,-1]]){
        const nx=x+dx, ny=y+dy, k=this.key(nx,ny);
        if(!this.inside(nx,ny) || parent.has(k)) continue;
        if([FLOOR,BLOCK,ENERGY].includes(this.grid[ny][nx])) { parent.set(k, [x,y]); q.push([nx,ny]); }
      }
    }
    return null;
  }
  rebuild(parent, end){
    const path=[]; let cur=end;
    while(cur){ path.push(cur); cur=parent.get(this.key(...cur)); }
    return path.reverse();
  }
  clearPath(path){
    let used=0;
    for(const [x,y] of path){
      if(x===this.center && y===this.center){ this.grid[y][x]=FLOOR; continue; }
      if(this.grid[y][x]===ENERGY){ used++; this.energy.delete(this.key(x,y)); }
      this.grid[y][x]=EMPTY;
    }
    this.grid[this.center][this.center]=FLOOR;
    return used;
  }
}

class EnergyManager {
  constructor(board, density){ this.board=board; this.density=density; }
  inSpawnZone(x,y){
    const s=this.board.size, c=this.board.center, margin=7, width=6;
    return (y<=margin && Math.abs(x-c)<=width) || (y>=s-1-margin && Math.abs(x-c)<=width) ||
           (x<=margin && Math.abs(y-c)<=width) || (x>=s-1-margin && Math.abs(y-c)<=width);
  }
  emptyCells(){
    const cells=[];
    for(let y=0;y<this.board.size;y++) for(let x=0;x<this.board.size;x++){
      if(this.board.insideRed(x,y) && this.board.grid[y][x]===EMPTY && this.board.dist(x,y)>=4 && !this.inSpawnZone(x,y)) cells.push([x,y]);
    }
    return cells;
  }
  ensure(){
    const empties=this.emptyCells();
    const target=Math.ceil(empties.length*this.density);
    const need=Math.max(0, target-this.board.energy.size);
    for(let i=0;i<need;i++) this.spawn();
  }
  spawn(){
    const cells=this.emptyCells(); if(!cells.length) return;
    const [x,y]=cells[Math.floor(Math.random()*cells.length)];
    this.board.grid[y][x]=ENERGY; this.board.energy.add(this.board.key(x,y));
  }
}

class Game {
  constructor(size, density){
    this.board=new Board(size); this.energyManager=new EnergyManager(this.board,density); this.dirIndex=0;
    this.score=0; this.fallInterval=500; this.lastFall=performance.now(); this.paused=false; this.over=false;
    this.flashPath=[]; this.flashUntil=0; this.toastUntil=0; this.combo=0; this.bestPath=0; this.crystals=0; this.clears=0;
    this.particles=[];
    this.resizeCanvas();
    this.energyManager.ensure(); this.current=this.spawnPiece(); this.updateHud();
  }
  resizeCanvas(){
    const maxW = Math.min(window.innerWidth*0.96, 980);
    const maxH = window.innerHeight < 760 ? window.innerHeight*0.58 : window.innerHeight*0.72;
    this.cellSize=Math.max(9, Math.min(28, Math.floor(Math.min(maxW, maxH)/this.board.size)));
    canvas.width=this.board.size*this.cellSize; canvas.height=this.board.size*this.cellSize;
  }
  spawnPiece(){
    const dir=DIR_ORDER[this.dirIndex]; this.dirIndex=(this.dirIndex+1)%DIR_ORDER.length;
    const kinds=Object.keys(SHAPES), kind=kinds[Math.floor(Math.random()*kinds.length)], c=this.board.center;
    if(dir==='UP') return new Piece(kind,dir,c,1);
    if(dir==='DOWN') return new Piece(kind,dir,c,this.board.size-3);
    if(dir==='LEFT') return new Piece(kind,dir,1,c);
    return new Piece(kind,dir,this.board.size-3,c);
  }
  tryMove(dx,dy){ const p=this.current; if(this.board.canPlace(p,p.x+dx,p.y+dy)){ p.x+=dx; p.y+=dy; return true; } return false; }
  rotate(){ const r=this.current.rotated(); if(this.board.canPlace(this.current,this.current.x,this.current.y,r)) this.current.blocks=r; }
  step(){
    if(this.paused||this.over) return;
    const [dx,dy]=DIR_VECTOR[this.current.dir];
    if(this.tryMove(dx,dy)) return;
    this.board.lock(this.current);
    this.spawnDust(this.current.cells(), 'stone');
    if(this.board.pieceOutsideRed(this.current)){ this.gameOver(); return; }
    let total=0, localCombo=0;
    while(true){
      const path=this.board.findPath(); if(!path) break;
      const used=this.board.clearPath(path); const len=path.length;
      localCombo++; this.combo++; this.bestPath=Math.max(this.bestPath,len); this.crystals+=used; this.clears++;
      const comboMult = 1 + Math.min(0.75, (localCombo-1)*0.2);
      const add=Math.floor((len + Math.floor(len*len/4) + used*20) * comboMult);
      total+=add; this.score+=add;
      this.flashPath=path; this.flashUntil=performance.now()+360; this.spawnDust(path, 'energy');
    }
    if(total>0) { this.showToast(localCombo>1 ? `连流 ×${localCombo}  +${total}` : `+${total}`); this.setObjective('已连通！能量流消除路径'); }
    else { this.combo=0; this.setObjective('目标：继续连接中心石核与发光水晶'); }
    this.energyManager.ensure(); this.current=this.spawnPiece(); this.updateHud();
  }
  spawnDust(cells, type){
    const cs=this.cellSize;
    for(const [x,y] of cells.slice(0, 70)){
      for(let i=0;i<(type==='energy'?3:1);i++){
        this.particles.push({ x:(x+.5)*cs, y:(y+.5)*cs, vx:(Math.random()-.5)*1.8, vy:(Math.random()-.5)*1.8, life: type==='energy'?34:18, type });
      }
    }
  }
  updateParticles(){
    for(const p of this.particles){ p.x+=p.vx; p.y+=p.vy; p.vy+=0.015; p.life--; }
    this.particles=this.particles.filter(p=>p.life>0);
  }
  showToast(text){ const t=document.getElementById('toast'); t.textContent=text; t.classList.remove('hidden'); this.toastUntil=performance.now()+720; }
  setObjective(text){ document.getElementById('objectiveText').textContent=text; }
  updateHud(){ document.getElementById('score').textContent=this.score; document.getElementById('mapInfo').textContent=`${this.board.size}×${this.board.size}`; document.getElementById('energyInfo').textContent=this.board.energy.size; document.getElementById('dirInfo').textContent=DIR_LABEL[this.current?.dir]||'-'; }
  gameOver(){
    this.over=true; this.spawnDust(this.current.cells(), 'danger');
    document.getElementById('overlayTitle').textContent='石阵崩塌';
    document.getElementById('overlayText').textContent=`最终分数：${this.score}`;
    document.getElementById('stats').innerHTML = `
      <div class="stat"><small>最长路径</small><b>${this.bestPath}</b></div>
      <div class="stat"><small>水晶连接</small><b>${this.crystals}</b></div>
      <div class="stat"><small>消除次数</small><b>${this.clears}</b></div>
      <div class="stat"><small>地图规模</small><b>${this.board.size}×${this.board.size}</b></div>`;
    setTimeout(()=>document.getElementById('overlay').classList.remove('hidden'), 280);
  }
  update(now){
    if(!this.paused && !this.over && now-this.lastFall>=this.fallInterval){ this.lastFall=now; this.step(); }
    if(this.toastUntil && now>this.toastUntil){ document.getElementById('toast').classList.add('hidden'); this.toastUntil=0; }
    document.getElementById('pauseBadge').classList.toggle('hidden', !this.paused);
    this.updateParticles();
  }
  draw(){
    const b=this.board, cs=this.cellSize;
    const grd=ctx.createLinearGradient(0,0,canvas.width,canvas.height); grd.addColorStop(0,'#071018'); grd.addColorStop(1,'#111827');
    ctx.fillStyle=grd; ctx.fillRect(0,0,canvas.width,canvas.height);
    for(let y=0;y<b.size;y++) for(let x=0;x<b.size;x++){
      this.drawGridCell(x,y);
      const v=b.grid[y][x];
      if(v===FLOOR) this.pebble(x,y,COLORS.floor, .78);
      else if(v===BLOCK) this.pebble(x,y,COLORS.block, .86);
      else if(v===ENERGY) this.crystal(x,y);
    }
    this.core(b.center,b.center);
    if(performance.now()<this.flashUntil) this.energyPath(this.flashPath);
    this.drawRedLine();
    this.drawSpawnArrows();
    for(const [x,y] of this.current.cells()) if(b.inside(x,y)) this.pebble(x,y,COLORS[this.current.kind], .92, true);
    this.drawParticles();
  }
  drawGridCell(x,y){ const cs=this.cellSize; ctx.strokeStyle=COLORS.grid; ctx.lineWidth=1; ctx.strokeRect(x*cs,y*cs,cs,cs); }
  roundedRect(x,y,w,h,r){ ctx.beginPath(); ctx.roundRect(x,y,w,h,r); }
  pebble(x,y,color,scale=.86,shadow=false){
    const cs=this.cellSize, pad=cs*(1-scale)/2, r=Math.max(3,cs*.28);
    const px=x*cs+pad, py=y*cs+pad, s=cs*scale;
    if(shadow){ ctx.shadowBlur=10; ctx.shadowColor=color; } else ctx.shadowBlur=0;
    const g=ctx.createRadialGradient(px+s*.35,py+s*.25,s*.1,px+s*.5,py+s*.5,s*.72); g.addColorStop(0,'rgba(255,255,255,.55)'); g.addColorStop(.22,color); g.addColorStop(1,'rgba(33,39,48,.92)');
    ctx.fillStyle=g; this.roundedRect(px,py,s,s,r); ctx.fill(); ctx.shadowBlur=0;
    ctx.strokeStyle='rgba(255,255,255,.18)'; ctx.stroke();
  }
  core(x,y){ this.pebble(x,y,COLORS.center,.92,true); }
  crystal(x,y){
    const cs=this.cellSize, cx=(x+.5)*cs, cy=(y+.5)*cs, pulse=(Math.sin(performance.now()/190)+1)/2;
    ctx.save(); ctx.shadowBlur=12+10*pulse; ctx.shadowColor=COLORS.energy1;
    ctx.fillStyle=pulse>.48?COLORS.energy1:COLORS.energy2;
    ctx.beginPath(); ctx.moveTo(cx, y*cs+cs*.16); ctx.lineTo(x*cs+cs*.82, cy); ctx.lineTo(cx, y*cs+cs*.84); ctx.lineTo(x*cs+cs*.18, cy); ctx.closePath(); ctx.fill();
    ctx.strokeStyle='rgba(255,255,255,.65)'; ctx.stroke(); ctx.restore();
  }
  energyPath(path){
    const cs=this.cellSize; ctx.save(); ctx.shadowBlur=18; ctx.shadowColor='#e0f2fe';
    for(const [x,y] of path) { ctx.fillStyle='rgba(248,250,252,.9)'; ctx.fillRect(x*cs+cs*.18,y*cs+cs*.18,cs*.64,cs*.64); }
    ctx.restore();
  }
  drawRedLine(){
    const b=this.board, cs=this.cellSize, left=(b.center-b.redRadius)*cs, top=(b.center-b.redRadius)*cs, size=(b.redRadius*2+1)*cs;
    ctx.strokeStyle=COLORS.red; ctx.lineWidth=3; ctx.setLineDash([10,6]); ctx.strokeRect(left,top,size,size); ctx.setLineDash([]); ctx.lineWidth=1;
  }
  drawSpawnArrows(){
    const b=this.board, cs=this.cellSize, c=b.center, dir=this.current.dir;
    ctx.save(); ctx.fillStyle='rgba(103,232,249,.75)'; ctx.font=`${Math.max(14,cs*1.1)}px sans-serif`; ctx.textAlign='center'; ctx.textBaseline='middle';
    if(dir==='UP') ctx.fillText('↓', (c+.5)*cs, 1.5*cs);
    if(dir==='DOWN') ctx.fillText('↑', (c+.5)*cs, (b.size-1.5)*cs);
    if(dir==='LEFT') ctx.fillText('→', 1.5*cs, (c+.5)*cs);
    if(dir==='RIGHT') ctx.fillText('←', (b.size-1.5)*cs, (c+.5)*cs);
    ctx.restore();
  }
  drawParticles(){
    for(const p of this.particles){
      const a=Math.max(0,p.life/(p.type==='energy'?34:18));
      ctx.fillStyle=p.type==='energy'?`rgba(103,232,249,${a})`:p.type==='danger'?`rgba(251,113,133,${a})`:`rgba(203,213,225,${a})`;
      ctx.beginPath(); ctx.arc(p.x,p.y,Math.max(1,this.cellSize*.12*a),0,Math.PI*2); ctx.fill();
    }
  }
}

function startGame(){
  document.getElementById('menu').classList.add('hidden');
  document.getElementById('gameView').classList.remove('hidden');
  document.getElementById('overlay').classList.add('hidden');
  game = new Game(selectedSize, density);
  if(loopId) cancelAnimationFrame(loopId);
  loopId=requestAnimationFrame(loop);
}
function loop(now){ if(game){ game.update(now); game.draw(); } loopId=requestAnimationFrame(loop); }
function returnToMenu(){ document.getElementById('overlay').classList.add('hidden'); document.getElementById('gameView').classList.add('hidden'); document.getElementById('menu').classList.remove('hidden'); game=null; }
function action(name){
  if(!game||game.over) return; const d=game.current.dir;
  if(name==='left' && ['UP','DOWN'].includes(d)) game.tryMove(-1,0);
  if(name==='right' && ['UP','DOWN'].includes(d)) game.tryMove(1,0);
  if(name==='up' && ['LEFT','RIGHT'].includes(d)) game.tryMove(0,-1);
  if(name==='down' && ['LEFT','RIGHT'].includes(d)) game.tryMove(0,1);
  if(name==='rotate') game.rotate();
  if(name==='fast') game.step();
  game.updateHud();
}

document.getElementById('startBtn').onclick=startGame;
document.getElementById('restartBtn').onclick=returnToMenu;
document.getElementById('rulesBtn').onclick=()=>document.getElementById('rules').classList.toggle('hidden');
document.getElementById('densitySlider').oninput=e=>{ density=parseFloat(e.target.value); document.getElementById('densityLabel').textContent=density.toFixed(3); };
document.querySelectorAll('#sizeButtons button').forEach(btn=>btn.onclick=()=>{ document.querySelectorAll('#sizeButtons button').forEach(b=>b.classList.remove('active')); btn.classList.add('active'); selectedSize=parseInt(btn.dataset.size); });

document.addEventListener('keydown', e=>{
  if(!game) return;
  if(e.code==='ArrowLeft') action('left'); else if(e.code==='ArrowRight') action('right'); else if(e.code==='ArrowUp') action('up'); else if(e.code==='ArrowDown') action('down');
  else if(e.code==='Space') { e.preventDefault(); action('rotate'); }
  else if(e.key.toLowerCase()==='s') action('fast');
  else if(e.key.toLowerCase()==='p') game.paused=!game.paused;
  else if(e.key.toLowerCase()==='r') returnToMenu();
});
[['touchUp','up'],['touchLeft','left'],['touchRight','right'],['touchDown','down'],['touchRotate','rotate'],['touchFast','fast']].forEach(([id,a])=>document.getElementById(id).onclick=()=>action(a));
window.addEventListener('resize',()=>{ if(game) game.resizeCanvas(); });
