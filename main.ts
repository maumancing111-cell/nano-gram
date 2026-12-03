// Nonogram solver entry for make.fun "Build the best nonogram solver, 2 December 2026".
// Own implementation: exact DP line solving to a fixed point, count-guided probing,
// line-placement branching on 2-placement lines, marginal-guided cell branching.
// Deterministic: all budgets are counted in line solves, never wall-clock time.
const UNKNOWN=0, FILLED=1, EMPTY=2;
const MAXL=72, MAXK=26;
// scratch
const emptyPre=new Int32Array(MAXL+1), filledPre=new Int32Array(MAXL+1);
const fwd=new Uint8Array(MAXK*(MAXL+1));
const bwd=new Uint8Array(MAXK*(MAXL+2));
const cnt=new Int32Array(MAXK*(MAXL+1));
const canEmpty=new Uint8Array(MAXL);
const fillMark=new Int32Array(MAXL+1);

/** Solve one line exactly. line: Int8Array-like (0/1/2), clue: number[]. out: Int8Array same length, receives forced values. Returns false on contradiction. */
function solveLine(line, clue, out){
  const L=line.length, k=clue.length;
  emptyPre[0]=0; filledPre[0]=0;
  for(let i=0;i<L;i++){ emptyPre[i+1]=emptyPre[i]+(line[i]===EMPTY?1:0); filledPre[i+1]=filledPre[i]+(line[i]===FILLED?1:0); }
  const noEmpty=(a,b)=>emptyPre[b]-emptyPre[a]===0;
  const noFilled=(a,b)=>filledPre[b]-filledPre[a]===0;
  const W1=L+1;
  for(let i=0;i<=L;i++) fwd[i]=noFilled(0,i)?1:0;
  for(let j=1;j<=k;j++){
    const len=clue[j-1]; const base=j*W1, prev=(j-1)*W1;
    fwd[base]=0;
    for(let i=1;i<=L;i++){
      let ok = fwd[base+i-1]===1 && line[i-1]!==FILLED;
      const s=i-len;
      if(!ok && s>=0 && noEmpty(s,i)){
        if(j===1) ok=fwd[s]===1;
        else ok = s>=1 && line[s-1]!==FILLED && fwd[prev+s-1]===1;
      }
      fwd[base+i]=ok?1:0;
    }
  }
  if(fwd[k*W1+L]!==1) return false;
  const W2=L+2;
  for(let j=0;j<=k;j++){ bwd[j*W2+L]=0; bwd[j*W2+L+1]=0; }
  for(let i=0;i<=L;i++) bwd[k*W2+i]=noFilled(i,L)?1:0;
  for(let j=k-1;j>=0;j--){
    const len=clue[j]; const base=j*W2, next=(j+1)*W2;
    for(let i=L-1;i>=0;i--){
      let ok = line[i]!==FILLED && bwd[base+i+1]===1;
      const e=i+len;
      if(!ok && e<=L && noEmpty(i,e)){
        if(j===k-1) ok=bwd[k*W2+e]===1;
        else ok = e<L && line[e]!==FILLED && bwd[next+e+1]===1;
      }
      bwd[base+i]=ok?1:0;
    }
  }
  for(let c=0;c<L;c++) canEmpty[c]=0;
  for(let c=0;c<L;c++){
    if(line[c]===FILLED) continue;
    for(let j=0;j<=k;j++){
      if(fwd[j*W1+c]===1 && bwd[j*W2+c+1]===1){ canEmpty[c]=1; break; }
    }
  }
  for(let i=0;i<=L;i++) fillMark[i]=0;
  for(let j=0;j<k;j++){
    const len=clue[j];
    for(let s=0;s+len<=L;s++){
      if(!noEmpty(s,s+len)) continue;
      const left = j===0 ? fwd[s]===1 : s>=1 && line[s-1]!==FILLED && fwd[j*W1+s-1]===1;
      if(!left) continue;
      const e=s+len;
      const right = j===k-1 ? bwd[k*W2+e]===1 : e<L && line[e]!==FILLED && bwd[(j+1)*W2+e+1]===1;
      if(!right) continue;
      fillMark[s]++; fillMark[e]--;
    }
  }
  let run=0;
  for(let c=0;c<L;c++){
    run+=fillMark[c];
    const f=run>0, e=canEmpty[c]===1;
    if(!f && !e) return false;
    out[c]= f&&e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

/** Count placements of a line consistent with known cells, capped at cap. */
function countPlacements(line, clue, cap){
  const L=line.length, k=clue.length;
  const W1=L+1;
  // cnt[j*W1+i]: ways to place first j blocks in first i cells
  for(let i=0;i<=L;i++) cnt[i]= (lineHasFilled(0,i)?0:1);
  function lineHasFilled(a,b){ for(let i=a;i<b;i++) if(line[i]===FILLED) return true; return false; }
  for(let j=1;j<=k;j++){
    const len=clue[j-1]; const base=j*W1, prev=(j-1)*W1;
    cnt[base]=0;
    for(let i=1;i<=L;i++){
      let v=0;
      if(line[i-1]!==FILLED) v+=cnt[base+i-1];
      const s=i-len;
      if(s>=0){
        let ok=true;
        for(let t=s;t<i;t++) if(line[t]===EMPTY){ ok=false; break; }
        if(ok){
          if(j===1) v+=cnt[s];
          else if(s>=1 && line[s-1]!==FILLED) v+=cnt[prev+s-1];
        }
      }
      cnt[base+i]= v>cap?cap:v;
    }
  }
  return cnt[k*W1+L];
}

/** Enumerate placements (Uint8Array of 0/1 with 1=filled) up to cap. */
function enumPlacements(line, clue, cap){
  const L=line.length, k=clue.length;
  const out=[];
  const cur=new Uint8Array(L);
  // rec(j, pos): block j must start at >= pos; cell pos-1 (if j>0) is the separator and must not be FILLED.
  function rec(j, pos){
    if(out.length>=cap) return;
    if(j===k){
      for(let i=pos-1;i<L;i++) if(i>=0 && line[i]===FILLED) return;
      out.push(cur.slice()); return;
    }
    if(j>0 && pos-1>=0 && line[pos-1]===FILLED) return;
    const len=clue[j];
    let rem=0; for(let t=j;t<k;t++) rem+=clue[t]+(t>j?1:0);
    for(let s=pos; s+len<=L; s++){
      if(s+rem>L) break;
      let ok=true;
      for(let t=pos;t<s;t++) if(line[t]===FILLED){ ok=false; break; }
      if(!ok) continue;
      for(let t=s;t<s+len;t++) if(line[t]===EMPTY){ ok=false; break; }
      if(!ok) continue;
      for(let t=s;t<s+len;t++) cur[t]=1;
      rec(j+1, s+len+1);
      for(let t=s;t<s+len;t++) cur[t]=0;
      if(out.length>=cap) return;
      if(line[s]===FILLED) break;
    }
  }
  rec(0,0);
  return out;
}

function verify(puzzle, grid){
  const {width:W,height:H,rows,cols}=puzzle;
  const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  const lineClue=(cells)=>{ const o=[]; let r=0; for(const c of cells){ if(c===FILLED) r++; else if(r){o.push(r);r=0;} } if(r) o.push(r); return o; };
  for(let y=0;y<H;y++) if(!same(lineClue(grid.subarray(y*W,(y+1)*W)),rows[y])) return false;
  for(let x=0;x<W;x++){ const col=[]; for(let y=0;y<H;y++) col.push(grid[y*W+x]); if(!same(lineClue(col),cols[x])) return false; }
  return true;
}

function lineSolve(puzzle, grid, budget, dirtyRows=null, dirtyCols=null){
  const {width:W,height:H,rows,cols}=puzzle;
  const rowDirty=dirtyRows??new Uint8Array(H).fill(1);
  const colDirty=dirtyCols??new Uint8Array(W).fill(1);
  const rowBuf=new Int8Array(W), rowOut=new Int8Array(W);
  const colBuf=new Int8Array(H), colOut=new Int8Array(H);
  let work=0;
  for(let more=true; more;){
    more=false;
    for(let y=0;y<H;y++){
      if(!rowDirty[y]) continue; rowDirty[y]=0;
      let unknown=0;
      for(let x=0;x<W;x++){ rowBuf[x]=grid[y*W+x]; if(rowBuf[x]===UNKNOWN) unknown++; }
      if(unknown===0) continue;
      if(++work>budget) return {status:'stuck',work};
      if(!solveLine(rowBuf,rows[y],rowOut)) return {status:'contradiction',work};
      for(let x=0;x<W;x++) if(rowOut[x]!==rowBuf[x]){ grid[y*W+x]=rowOut[x]; colDirty[x]=1; more=true; }
    }
    for(let x=0;x<W;x++){
      if(!colDirty[x]) continue; colDirty[x]=0;
      let unknown=0;
      for(let y=0;y<H;y++){ colBuf[y]=grid[y*W+x]; if(colBuf[y]===UNKNOWN) unknown++; }
      if(unknown===0) continue;
      if(++work>budget) return {status:'stuck',work};
      if(!solveLine(colBuf,cols[x],colOut)) return {status:'contradiction',work};
      for(let y=0;y<H;y++) if(colOut[y]!==colBuf[y]){ grid[y*W+x]=colOut[y]; rowDirty[y]=1; more=true; }
    }
  }
  for(let i=0;i<grid.length;i++) if(grid[i]===UNKNOWN) return {status:'stuck',work};
  return {status: verify(puzzle,grid)?'solved':'contradiction', work};
}

/** Per-cell filled-placement counts for a line (Float64, exact up to 2^53). Returns {total, filled:Float64Array}. */
function countMarginals(line, clue){
  const L=line.length, k=clue.length;
  const W=L+1;
  const fc=new Float64Array((k+1)*W);
  const bc=new Float64Array((k+1)*W);
  // fc[j][i]: ways to place first j blocks in first i cells
  for(let i=0;i<=L;i++){ let hasF=false; for(let t=0;t<i;t++) if(line[t]===FILLED){hasF=true;break;} fc[i]=hasF?0:1; }
  for(let j=1;j<=k;j++){
    const len=clue[j-1], base=j*W, prev=(j-1)*W;
    fc[base]=0;
    for(let i=1;i<=L;i++){
      let v=0;
      if(line[i-1]!==FILLED) v+=fc[base+i-1];
      const s=i-len;
      if(s>=0){
        let ok=true; for(let t=s;t<i;t++) if(line[t]===EMPTY){ok=false;break;}
        if(ok){
          if(j===1) v+=fc[s];
          else if(s>=1 && line[s-1]!==FILLED) v+=fc[prev+s-1];
        }
      }
      fc[base+i]=v;
    }
  }
  // bc[j][i]: ways to place blocks j..k-1 in cells [i, L)
  for(let i=0;i<=L;i++){ let hasF=false; for(let t=i;t<L;t++) if(line[t]===FILLED){hasF=true;break;} bc[k*W+i]=hasF?0:1; }
  for(let j=k-1;j>=0;j--){
    const len=clue[j], base=j*W, next=(j+1)*W;
    bc[base+L]=0;
    for(let i=L-1;i>=0;i--){
      let v=0;
      if(line[i]!==FILLED) v+=bc[base+i+1];
      const e=i+len;
      if(e<=L){
        let ok=true; for(let t=i;t<e;t++) if(line[t]===EMPTY){ok=false;break;}
        if(ok){
          if(j===k-1) v+=bc[k*W+e];
          else if(e<L && line[e]!==FILLED) v+=bc[next+e+1];
        }
      }
      bc[base+i]=v;
    }
  }
  const total=fc[k*W+L];
  const filled=new Float64Array(L);
  for(let j=0;j<k;j++){
    const len=clue[j];
    for(let s=0;s+len<=L;s++){
      let ok=true; for(let t=s;t<s+len;t++) if(line[t]===EMPTY){ok=false;break;}
      if(!ok) continue;
      let before, after;
      if(j===0) before=fc[s];
      else { if(s<1 || line[s-1]===FILLED) continue; before=fc[j*W+s-1]; }
      const e=s+len;
      if(j===k-1) after=bc[k*W+e];
      else { if(e>=L || line[e]===FILLED) continue; after=bc[(j+1)*W+e+1]; }
      const ways=before*after;
      if(ways===0) continue;
      for(let c=s;c<e;c++) filled[c]+=ways;
    }
  }
  return {total, filled};
}

function readPuzzle(text){const lines=text.trim().split('\n');const [w,h]=lines[0].split(' ').map(Number);const clue=l=>l.trim()==='0'?[]:l.trim().split(' ').map(Number);return {width:w,height:h,rows:lines.slice(1,1+h).map(clue),cols:lines.slice(1+h,1+h+w).map(clue)};}

function makeSolver(puzzle, opts={}){
  const {width:W,height:H,rows,cols}=puzzle;
  const budget=opts.budget??3000000;
  const probeCap=opts.probeCap??800;      // max line-solve work per probe call
  const probeMaxCells=opts.probeMaxCells??600;
  const fullProbe=opts.fullProbe??false;
  const probeOff=opts.probeOff??false;
  const smartProbe=opts.smartProbe??false;
  const smartCap=opts.smartCap??20000;
  const lineBranchMax=opts.lineBranchMax??16;
  let work=0, nodes=0, probes=0, lineBranches=0, cellBranches=0;
  let out=false;
  const rowBuf=new Int8Array(W), colBuf=new Int8Array(H);
  function getRow(grid,y){ for(let x=0;x<W;x++) rowBuf[x]=grid[y*W+x]; return rowBuf; }
  function getCol(grid,x){ for(let y=0;y<H;y++) colBuf[y]=grid[y*W+x]; return colBuf; }
  function setRow(grid,y,arr){ for(let x=0;x<W;x++) grid[y*W+x]=arr[x]; }
  function setCol(grid,x,arr){ for(let y=0;y<H;y++) grid[y*W+x]=arr[y]; }

  function trial(grid, cell, value, budgetLeft){
    const g=grid.slice(); g[cell]=value;
    const dr=new Uint8Array(H), dc=new Uint8Array(W);
    dr[(cell/W)|0]=1; dc[cell%W]=1;
    const r=lineSolve(puzzle,g,budgetLeft,dr,dc);
    return {grid:g,status:r.status,work:r.work};
  }
  // capped probing, cells ordered by lines with fewest unknowns first
  function probe(grid, budgetLeft){
    probes++;
    let pw=0;
    let r=lineSolve(puzzle,grid,Math.min(budgetLeft,100000));
    pw+=r.work; work+=r.work;
    if(r.status!=='stuck' || (!fullProbe && pw>probeCap)) return {status:r.status, work:pw};
    if(fullProbe){ /* no cap */ }
    // build cell order
    const rowUnk=new Int32Array(H), colUnk=new Int32Array(W);
    for(let y=0;y<H;y++) for(let x=0;x<W;x++) if(grid[y*W+x]===UNKNOWN){ rowUnk[y]++; colUnk[x]++; }
    const lines=[];
    for(let y=0;y<H;y++) if(rowUnk[y]>0) lines.push({isRow:true,idx:y,n:rowUnk[y]});
    for(let x=0;x<W;x++) if(colUnk[x]>0) lines.push({isRow:false,idx:x,n:colUnk[x]});
    lines.sort((a,b)=>a.n-b.n);
    const order=[]; const seen=new Uint8Array(W*H);
    for(const ln of lines){
      if(ln.isRow){ for(let x=0;x<W;x++){ const c=ln.idx*W+x; if(grid[c]===UNKNOWN && !seen[c]){ seen[c]=1; order.push(c); } } }
      else { for(let y=0;y<H;y++){ const c=y*W+ln.idx; if(grid[c]===UNKNOWN && !seen[c]){ seen[c]=1; order.push(c); } } }
      if(order.length>=probeMaxCells) break;
    }
    for(let moved=true; moved;){
      moved=false;
      for(let oi=0; oi<order.length; oi++){
        if(!fullProbe && pw>probeCap) return {status:'stuck', work:pw};
        const cell=order[oi];
        if(grid[cell]!==UNKNOWN) continue;
        const left=Math.max(0, fullProbe? budgetLeft-pw : Math.min(budgetLeft-pw, probeCap-pw));
        if(left<=0) return {status:'stuck', work:pw};
        const a=trial(grid,cell,FILLED,left); pw+=a.work; work+=a.work;
        if(a.status==='solved'){ grid.set(a.grid); return {status:'solved', work:pw}; }
        const b=trial(grid,cell,EMPTY,left); pw+=b.work; work+=b.work;
        if(!fullProbe && pw>probeCap) return {status:'stuck', work:pw};
        if(b.status==='solved' && a.status==='contradiction'){ grid.set(b.grid); return {status:'solved', work:pw}; }
        if(a.status==='contradiction' && b.status==='contradiction') return {status:'contradiction', work:pw};
        let changed=false;
        if(a.status==='contradiction'){ grid.set(b.grid); changed=true; }
        else if(b.status==='contradiction'){ grid.set(a.grid); changed=true; }
        else {
          for(let i=0;i<grid.length;i++) if(grid[i]===UNKNOWN && a.grid[i]!==UNKNOWN && a.grid[i]===b.grid[i]){ grid[i]=a.grid[i]; changed=true; }
          if(changed){
            const rr=lineSolve(puzzle,grid,Math.min(budgetLeft-pw,100000)); pw+=rr.work; work+=rr.work;
            if(rr.status!=='stuck') return {status:rr.status, work:pw};
          }
        }
        if(changed) moved=true;
      }
    }
    return {status:'stuck', work:pw};
  }
  // count-guided probing: only try cells in lines with few placements
  function probeSmart(grid, budgetLeft){
    probes++;
    let pw=0;
    let r=lineSolve(puzzle,grid,Math.min(budgetLeft,100000));
    pw+=r.work; work+=r.work;
    if(r.status!=='stuck') return {status:r.status, work:pw};
    for(let pass=0; pass<20; pass++){
      if(pw>20000) return {status:'stuck', work:pw};
      // counts per line
      const rowCnt=new Float64Array(H), colCnt=new Float64Array(W);
      for(let y=0;y<H;y++){ rowCnt[y]=countPlacements(getRow(grid,y),rows[y],smartCap+1); work+=1; }
      for(let x=0;x<W;x++){ colCnt[x]=countPlacements(getCol(grid,x),cols[x],smartCap+1); work+=1; }
      const cands=[];
      for(let y=0;y<H;y++) for(let x=0;x<W;x++){
        const c=y*W+x;
        if(grid[c]!==UNKNOWN) continue;
        const m=Math.min(rowCnt[y],colCnt[x]);
        if(m<=smartCap) cands.push({c, m});
      }
      if(cands.length===0) return {status:'stuck', work:pw};
      cands.sort((a,b)=> a.m-b.m || a.c-b.c);
      let moved=false;
      for(const {c:cell} of cands){
        if(pw>20000) return {status:'stuck', work:pw};
        if(grid[cell]!==UNKNOWN) continue;
        const left=Math.max(0, budgetLeft-pw);
        if(left<=0) return {status:'stuck', work:pw};
        const a=trial(grid,cell,FILLED,left); pw+=a.work; work+=a.work;
        if(a.status==='solved'){ grid.set(a.grid); return {status:'solved', work:pw}; }
        const b=trial(grid,cell,EMPTY,left); pw+=b.work; work+=b.work;
        if(b.status==='solved' && a.status==='contradiction'){ grid.set(b.grid); return {status:'solved', work:pw}; }
        if(a.status==='contradiction' && b.status==='contradiction') return {status:'contradiction', work:pw};
        let changed=false;
        if(a.status==='contradiction'){ grid.set(b.grid); changed=true; }
        else if(b.status==='contradiction'){ grid.set(a.grid); changed=true; }
        else {
          for(let i=0;i<grid.length;i++) if(grid[i]===UNKNOWN && a.grid[i]!==UNKNOWN && a.grid[i]===b.grid[i]){ grid[i]=a.grid[i]; changed=true; }
          if(changed){
            const rr=lineSolve(puzzle,grid,Math.min(budgetLeft-pw,100000)); pw+=rr.work; work+=rr.work;
            if(rr.status!=='stuck') return {status:rr.status, work:pw};
          }
        }
        if(changed) moved=true;
      }
      if(!moved) return {status:'stuck', work:pw};
    }
    return {status:'stuck', work:pw};
  }
  function branchCell(grid){
    let best=-1, bestCount=Infinity;
    for(let y=0;y<H;y++){ let n=0, first=-1; for(let x=0;x<W;x++) if(grid[y*W+x]===UNKNOWN){ n++; if(first<0) first=y*W+x; } if(n>0&&n<bestCount){ bestCount=n; best=first; } }
    for(let x=0;x<W;x++){ let n=0, first=-1; for(let y=0;y<H;y++) if(grid[y*W+x]===UNKNOWN){ n++; if(first<0) first=y*W+x; } if(n>0&&n<bestCount){ bestCount=n; best=first; } }
    return best;
  }
  // pick line with smallest placement count among lines with fewest unknowns
  function pickLine(grid){
    const rowUnk=new Int32Array(H), colUnk=new Int32Array(W);
    for(let y=0;y<H;y++) for(let x=0;x<W;x++) if(grid[y*W+x]===UNKNOWN){ rowUnk[y]++; colUnk[x]++; }
    const cands=[];
    for(let y=0;y<H;y++) if(rowUnk[y]>0) cands.push({isRow:true,idx:y,n:rowUnk[y]});
    for(let x=0;x<W;x++) if(colUnk[x]>0) cands.push({isRow:false,idx:x,n:colUnk[x]});
    cands.sort((a,b)=>a.n-b.n);
    let best=null;
    const take=Math.min(12, cands.length);
    for(let i=0;i<take;i++){
      const c=cands[i];
      const line=c.isRow?getRow(grid,c.idx):getCol(grid,c.idx);
      const clue=c.isRow?rows[c.idx]:cols[c.idx];
      const cnt=countPlacements(line,clue,lineBranchMax+1);
      work+=1;
      if(cnt<=1) return {best:{isRow:c.isRow,idx:c.idx,count:cnt}, first:cands[0]};
      if(!best || cnt<best.count) best={isRow:c.isRow,idx:c.idx,count:cnt};
      if(cnt===2) break;
    }
    return {best, first:cands[0]};
  }
  // marginal-guided cell choice: most extreme marginal in the fewest-unknowns line
  function branchMarginal(grid, first){
    const line=first.isRow?getRow(grid,first.idx):getCol(grid,first.idx);
    const clue=first.isRow?rows[first.idx]:cols[first.idx];
    const {total, filled}=countMarginals(line, clue);
    if(total===0) return null;
    let bestCell=-1, bestScore=-1, bestVal=FILLED;
    const L=line.length;
    for(let i=0;i<L;i++){
      if(line[i]!==UNKNOWN) continue;
      const m=filled[i]/total;
      const score=Math.abs(m-0.5);
      if(score>bestScore){ bestScore=score; bestCell= first.isRow? first.idx*W+i : i*W+first.idx; bestVal= m>=0.5?FILLED:EMPTY; }
    }
    if(bestCell<0) return null;
    // refine with orthogonal line marginal
    const y=(bestCell/W)|0, x=bestCell%W;
    const oline=first.isRow?getCol(grid,x):getRow(grid,y);
    const oclue=first.isRow?cols[x]:rows[y];
    const om=countMarginals(oline, oclue);
    if(om.total>0){
      const oi= first.isRow? y : x;
      const m2=om.filled[oi]/om.total;
      const s2=Math.abs(m2-0.5);
      if(s2>bestScore){ bestVal= m2>=0.5?FILLED:EMPTY; }
      else if((m2>=0.5)!==(bestVal===FILLED) && s2>0.3){ /* disagree, keep stronger (first) */ }
    }
    return {cell:bestCell, firstVal:bestVal};
  }
  function visit(grid){
    if(out) return null;
    nodes++;
    const r=lineSolve(puzzle,grid,budget-work);
    work+=r.work;
    if(work>budget){ out=true; return null; }
    if(r.status==='contradiction') return null;
    if(r.status==='solved') return grid;
    // probing first (the main engine), then branch
    const pr= probeOff? {status:'stuck'} : smartProbe? probeSmart(grid, budget-work) : probe(grid, budget-work);
    if(work>budget){ out=true; return null; }
    if(pr.status==='contradiction') return null;
    if(pr.status==='solved') return grid;
    // line branching only on a 2-placement line
    const pick=pickLine(grid);
    if(pick && pick.best && pick.best.count===2){
      lineBranches++;
      const line=pick.best.isRow?getRow(grid,pick.best.idx):getCol(grid,pick.best.idx);
      const clue=pick.best.isRow?rows[pick.best.idx]:cols[pick.best.idx];
      const pls=enumPlacements(line,clue,2);
      for(const pl of pls){
        const g=grid.slice();
        if(pick.best.isRow) setRow(g,pick.best.idx,pl); else setCol(g,pick.best.idx,pl);
        const s=visit(g);
        if(s) return s;
        if(out) return null;
      }
      return null;
    }
    // cell branching (marginal-guided)
    cellBranches++;
    const bm=pick.first? branchMarginal(grid, pick.first): null;
    const cell=bm? bm.cell : branchCell(grid);
    if(cell<0) return null;
    const order= bm? [bm.firstVal, bm.firstVal===FILLED?EMPTY:FILLED] : [FILLED,EMPTY];
    for(const v of order){
      const g=grid.slice(); g[cell]=v;
      const s=visit(g);
      if(s) return s;
      if(out) return null;
    }
    return null;
  }
  const start=new Int8Array(W*H);
  const sol=visit(start);
  return {solution: sol, work, nodes, probes, lineBranches, cellBranches, complete:!out, solved:!!sol};
}

// ---------- driver: read /input, solve each puzzle, write /output ----------
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function budgetFor(p){
  const n = Math.max(p.width, p.height);
  if (n <= 30) return 60000;
  if (n <= 50) return 250000;
  return 100000;
}
function gridText(p, grid){
  const rows=[];
  for(let y=0;y<p.height;y++){
    let s='';
    for(let x=0;x<p.width;x++){ const v=grid[y*p.width+x]; s+= v===FILLED ? '#' : '.'; }
    rows.push(s);
  }
  return rows.join('\n')+'\n';
}
for(const id of readdirSync(IN).sort()){
  const puzzle = readPuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const r = makeSolver(puzzle, { budget: budgetFor(puzzle), smartProbe: true, smartCap: 1000000 });
  const grid = r.solution ?? new Int8Array(puzzle.width*puzzle.height);
  // If unsolved, the grid returned by the search is not available; use an all-empty grid (valid format, 0 points).
  // makeSolver returns only the solution; on failure we fall back to all-empty.
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), gridText(puzzle, grid));
}
