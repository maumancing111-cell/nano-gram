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

function lineMatches(cells, clue){
  const o=[]; let r=0;
  for(const c of cells){ if(c===FILLED) r++; else if(r){o.push(r);r=0;} }
  if(r) o.push(r);
  return o.length===clue.length && o.every((v,i)=>v===clue[i]);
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
      if(unknown===0){ if(!lineMatches(rowBuf, rows[y])) return {status:'contradiction',work}; continue; }
      if(++work>budget) return {status:'stuck',work};
      if(!solveLine(rowBuf,rows[y],rowOut)) return {status:'contradiction',work};
      for(let x=0;x<W;x++) if(rowOut[x]!==rowBuf[x]){ grid[y*W+x]=rowOut[x]; colDirty[x]=1; more=true; }
    }
    for(let x=0;x<W;x++){
      if(!colDirty[x]) continue; colDirty[x]=0;
      let unknown=0;
      for(let y=0;y<H;y++){ colBuf[y]=grid[y*W+x]; if(colBuf[y]===UNKNOWN) unknown++; }
      if(unknown===0){ if(!lineMatches(colBuf, cols[x])) return {status:'contradiction',work}; continue; }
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

class TrailSolver {
  constructor(puzzle, opts={}){
    this.p=puzzle; this.W=puzzle.width; this.H=puzzle.height;
    this.grid=new Int8Array(this.W*this.H);
    this.trail=new Int32Array(this.W*this.H*4);
    this.trailLen=0;
    this.work=0; this.nodes=0; this.maxDepth=0; this.lineBranches=0; this.cellBranches=0;
    this.nodeLimit=opts.nodeLimit??100000;
    this.lineBranchCap=opts.lineBranchCap??64;
    this.rowBuf=new Int8Array(this.W); this.rowOut=new Int8Array(this.W);
    this.colBuf=new Int8Array(this.H); this.colOut=new Int8Array(this.H);
    this.rowQ=new Int32Array(this.H); this.colQ=new Int32Array(this.W);
    this.rowInQ=new Uint8Array(this.H); this.colInQ=new Uint8Array(this.W);
    this.bestUnknown=Infinity; this.bestGrid=null;
    this.belief=null; this.baseTrail=0;
  }
  loadGrid(g){
    this.grid.set(g);
    this.trailLen=0;
    this.baseTrail=0;
  }
  // branch cell: most confident unknown by BP belief if available, else marginal
  pickBPCell(){
    if(!this.belief) return null;
    let best=-1, bestConf=-1, bestVal=FILLED;
    for(let i=0;i<this.grid.length;i++){
      if(this.grid[i]!==UNKNOWN) continue;
      const conf=Math.abs(this.belief[i]-0.5);
      if(conf>bestConf){ bestConf=conf; best=i; bestVal=this.belief[i]>=0.5?FILLED:EMPTY; }
    }
    return best<0?null:{cell:best, firstVal:bestVal};
  }
  setCell(c, v){
    if(this.grid[c]!==UNKNOWN) return this.grid[c]===v;
    this.grid[c]=v; this.trail[this.trailLen++]=c;
    return true;
  }
  undoTo(n){
    while(this.trailLen>n){ this.grid[this.trail[--this.trailLen]]=UNKNOWN; }
  }
  // propagate with dirty queues; returns 'solved'|'stuck'|'contradiction'
  propagate(){
    const {p, W, H} = this;
    let rq=0, rh=0, cq=0, ch=0;
    for(let y=0;y<H;y++){ this.rowQ[rh++]=y; this.rowInQ[y]=1; }
    for(let x=0;x<W;x++){ this.colQ[ch++]=x; this.colInQ[x]=1; }
    while(rh>0 || ch>0){
      while(rh>0){
        const y=this.rowQ[--rh]; this.rowInQ[y]=0;
        let unk=0; for(let x=0;x<W;x++){ this.rowBuf[x]=this.grid[y*W+x]; if(this.rowBuf[x]===UNKNOWN) unk++; }
        if(unk===0){ if(!lineMatches(this.rowBuf, p.rows[y])) return 'contradiction'; continue; }
        this.work++;
        if(!solveLine(this.rowBuf, p.rows[y], this.rowOut)) return 'contradiction';
        for(let x=0;x<W;x++) if(this.rowOut[x]!==this.rowBuf[x]){
          const c=y*W+x; this.grid[c]=this.rowOut[x]; this.trail[this.trailLen++]=c;
          if(!this.colInQ[x]){ this.colQ[ch++]=x; this.colInQ[x]=1; }
        }
      }
      while(ch>0){
        const x=this.colQ[--ch]; this.colInQ[x]=0;
        let unk=0; for(let y=0;y<H;y++){ this.colBuf[y]=this.grid[y*W+x]; if(this.colBuf[y]===UNKNOWN) unk++; }
        if(unk===0){ if(!lineMatches(this.colBuf, p.cols[x])) return 'contradiction'; continue; }
        this.work++;
        if(!solveLine(this.colBuf, p.cols[x], this.colOut)) return 'contradiction';
        for(let y=0;y<H;y++) if(this.colOut[y]!==this.colBuf[y]){
          const c=y*W+x; this.grid[c]=this.colOut[y]; this.trail[this.trailLen++]=c;
          if(!this.rowInQ[y]){ this.rowQ[rh++]=y; this.rowInQ[y]=1; }
        }
      }
    }
    for(let i=0;i<this.grid.length;i++) if(this.grid[i]===UNKNOWN) return 'stuck';
    return verify(this.p, this.grid) ? 'solved' : 'contradiction';
  }
  // propagate after a single-cell / line assignment: only its row+col are dirty initially
  propagateFrom(cells){
    const {p, W, H} = this;
    let rq=0, rh=0, cq=0, ch=0;
    const pushRow=y=>{ if(!this.rowInQ[y]){ this.rowQ[rh++]=y; this.rowInQ[y]=1; } };
    const pushCol=x=>{ if(!this.colInQ[x]){ this.colQ[ch++]=x; this.colInQ[x]=1; } };
    for(const c of cells){ pushRow((c/W)|0); pushCol(c%W); }
    while(rh>0 || ch>0){
      while(rh>0){
        const y=this.rowQ[--rh]; this.rowInQ[y]=0;
        let unk=0; for(let x=0;x<W;x++){ this.rowBuf[x]=this.grid[y*W+x]; if(this.rowBuf[x]===UNKNOWN) unk++; }
        if(unk===0){ if(!lineMatches(this.rowBuf, p.rows[y])) return 'contradiction'; continue; }
        this.work++;
        if(!solveLine(this.rowBuf, p.rows[y], this.rowOut)) return 'contradiction';
        for(let x=0;x<W;x++) if(this.rowOut[x]!==this.rowBuf[x]){
          const c=y*W+x; this.grid[c]=this.rowOut[x]; this.trail[this.trailLen++]=c;
          pushCol(x);
        }
      }
      while(ch>0){
        const x=this.colQ[--ch]; this.colInQ[x]=0;
        let unk=0; for(let y=0;y<H;y++){ this.colBuf[y]=this.grid[y*W+x]; if(this.colBuf[y]===UNKNOWN) unk++; }
        if(unk===0){ if(!lineMatches(this.colBuf, p.cols[x])) return 'contradiction'; continue; }
        this.work++;
        if(!solveLine(this.colBuf, p.cols[x], this.colOut)) return 'contradiction';
        for(let y=0;y<H;y++) if(this.colOut[y]!==this.colBuf[y]){
          const c=y*W+x; this.grid[c]=this.colOut[y]; this.trail[this.trailLen++]=c;
          pushRow(y);
        }
      }
    }
    for(let i=0;i<this.grid.length;i++) if(this.grid[i]===UNKNOWN) return 'stuck';
    return verify(this.p, this.grid) ? 'solved' : 'contradiction';
  }
  unknowns(){
    let n=0; for(let i=0;i<this.grid.length;i++) if(this.grid[i]===UNKNOWN) n++;
    return n;
  }
  // choose branching: line with smallest placement count among fewest-unknown lines
  pickBranch(){
    const {p,W,H}=this;
    const cands=[];
    for(let y=0;y<H;y++){ let n=0; for(let x=0;x<W;x++) if(this.grid[y*W+x]===UNKNOWN) n++; if(n>0) cands.push({isRow:true,idx:y,n}); }
    for(let x=0;x<W;x++){ let n=0; for(let y=0;y<H;y++) if(this.grid[y*W+x]===UNKNOWN) n++; if(n>0) cands.push({isRow:false,idx:x,n}); }
    cands.sort((a,b)=>a.n-b.n);
    const take=Math.min(10, cands.length);
    let best=null;
    for(let i=0;i<take;i++){
      const c=cands[i];
      let line;
      if(c.isRow){ for(let x=0;x<W;x++) this.rowBuf[x]=this.grid[c.idx*W+x]; line=this.rowBuf; }
      else { for(let y=0;y<H;y++) this.colBuf[y]=this.grid[y*W+c.idx]; line=this.colBuf; }
      const clue=c.isRow?p.rows[c.idx]:p.cols[c.idx];
      const cnt=countPlacements(line, clue, this.lineBranchCap+1);
      this.work++;
      if(cnt<=1) return {type:'line', line:c, count:cnt, first:cands[0]};
      if(!best || cnt<best.count) best={isRow:c.isRow, idx:c.idx, count:cnt};
    }
    return {type:'cell', first:cands[0], lineCount: best?best.count:Infinity, line:best};
  }
  branchMarginal(first){
    const {p,W}=this;
    let line, clue;
    if(first.isRow){ for(let x=0;x<W;x++) this.rowBuf[x]=this.grid[first.idx*W+x]; line=this.rowBuf; clue=p.rows[first.idx]; }
    else { for(let y=0;y<p.height;y++) this.colBuf[y]=this.grid[y*W+first.idx]; line=this.colBuf; clue=p.cols[first.idx]; }
    const {total, filled}=countMarginals(line, clue);
    if(total===0) return null;
    let bestCell=-1, bestScore=-1, bestVal=FILLED;
    for(let i=0;i<line.length;i++){
      if(line[i]!==UNKNOWN) continue;
      const m=filled[i]/total;
      const s=Math.abs(m-0.5);
      if(s>bestScore){ bestScore=s; bestCell= first.isRow? first.idx*W+i : i*W+first.idx; bestVal= m>=0.5?FILLED:EMPTY; }
    }
    return bestCell<0?null:{cell:bestCell, firstVal:bestVal, score:bestScore};
  }
  // Trail-based DFS: line-placement branching (count==2) first, then BP-guided cell branching.
  // Assumes grid loaded via loadGrid and propagate() already called; baseTrail is set by caller.
  searchTrail(nodeLimit){
    const self=this;
    let nodes=0;
    function rec(depth){
      nodes++;
      if(nodes>nodeLimit) return null;
      if(depth>self.maxDepth) self.maxDepth=depth;
      const pick=self.pickBranch();
      if(pick.line && pick.line.count>=2 && pick.line.count<=self.lineBranchCap){
        self.lineBranches++;
        const {isRow, idx}=pick.line;
        let line;
        if(isRow){ for(let x=0;x<self.W;x++) self.rowBuf[x]=self.grid[idx*self.W+x]; line=self.rowBuf; }
        else { for(let y=0;y<self.H;y++) self.colBuf[y]=self.grid[y*self.W+idx]; line=self.colBuf; }
        const clue=isRow?self.p.rows[idx]:self.p.cols[idx];
        const pls=enumPlacements(line, clue, self.lineBranchCap);
        if(self.belief){
          const logit=(b)=>{ const x=Math.max(1e-9, Math.min(1-1e-9, b)); return Math.log(x/(1-x)); };
          for(const pl of pls){
            let sc=0;
            for(let i=0;i<pl.length;i++){
              const c=isRow? idx*self.W+i : i*self.W+idx;
              const l=logit(self.belief[c]);
              sc+= pl[i]? l : -l;
            }
            pl._sc=sc;
          }
          pls.sort((a,b)=>b._sc-a._sc);
        }
        for(const pl of pls){
          const mark=self.trailLen;
          const changed=[]; let ok=true;
          for(let i=0;i<pl.length;i++){
            const c=isRow? idx*self.W+i : i*self.W+idx;
            const v=pl[i]?FILLED:EMPTY;
            if(self.grid[c]===UNKNOWN){ self.grid[c]=v; self.trail[self.trailLen++]=c; changed.push(c); }
            else if(self.grid[c]!==v){ ok=false; break; }
          }
          if(ok){
            const st=self.propagateFrom(changed);
            if(st==='solved') return self.grid.slice();
            if(st==='stuck'){
              const r=rec(depth+1);
              if(r) return r;
            }
          }
          self.undoTo(mark);
          if(nodes>nodeLimit) return null;
        }
        return null;
      }
      // cell branching
      self.cellBranches++;
      const bpCell=self.pickBPCell();
      let cell, order;
      if(bpCell){ cell=bpCell.cell; order=[bpCell.firstVal, bpCell.firstVal===FILLED?EMPTY:FILLED]; }
      else {
        const bm=pick.first? self.branchMarginal(pick.first): null;
        if(!bm) return null;
        cell=bm.cell; order=[bm.firstVal, bm.firstVal===FILLED?EMPTY:FILLED];
      }
      for(const v of order){
        const mark=self.trailLen;
        self.grid[cell]=v; self.trail[self.trailLen++]=cell;
        const st=self.propagateFrom([cell]);
        if(st==='solved') return self.grid.slice();
        if(st==='stuck'){
          const r=rec(depth+1);
          if(r) return r;
        }
        self.undoTo(mark);
        if(nodes>nodeLimit) return null;
      }
      return null;
    }
    const r=rec(0);
    this._trailNodes=nodes;
    return r;
  }
}

const LOG = Math.log;
function lse(a,b){ if(a===-Infinity) return b; if(b===-Infinity) return a; const m=Math.max(a,b); return m+LOG(Math.exp(a-m)+Math.exp(b-m)); }
function weightedMarginals(line, clue, prior){
  const L=line.length, k=clue.length;
  const W=L+1;
  const logP=new Float64Array(L), logQ=new Float64Array(L);
  for(let i=0;i<L;i++){
    const l=prior[i];
    // p = sigmoid(l), stable
    logP[i]= l>=0 ? -LOG(1+Math.exp(-l)) : l-LOG(1+Math.exp(l));
    logQ[i]= l>=0 ? -LOG(1+Math.exp(l)) : -l-LOG(1+Math.exp(-l));
    // log(1-p): if l>=0, -log(1+exp(l)); else -l - log(1+exp(-l))? check: 1-p = 1/(1+exp(l)); log = -log(1+exp(l)). For l<0: -log(1+exp(l)) fine directly.
    logQ[i]= -LOG(1+Math.exp(l));
    logP[i]= -LOG(1+Math.exp(-l));
  }
  // prefix sums of logP for block weights, and logQ for gaps
  const preP=new Float64Array(L+1), preQ=new Float64Array(L+1);
  for(let i=0;i<L;i++){ preP[i+1]=preP[i]+logP[i]; preQ[i+1]=preQ[i]+logQ[i]; }
  const NEG=-1e100;
  // alpha[j][i]: log weight of placing first j blocks in first i cells
  const alpha=new Float64Array((k+1)*W).fill(NEG);
  // alpha[0][i]: all empty in [0,i): need no FILLED cells
  alpha[0]=0;
  for(let i=1;i<=L;i++){
    if(line[i-1]===FILLED) alpha[i]=NEG;
    else alpha[i]=alpha[i-1]===NEG?NEG:alpha[i-1]+logQ[i-1];
  }
  for(let j=1;j<=k;j++){
    const len=clue[j-1];
    alpha[j*W]=NEG;
    for(let i=1;i<=L;i++){
      let v=NEG;
      // cell i-1 empty
      if(line[i-1]!==FILLED && alpha[j*W+i-1]!==NEG) v=alpha[j*W+i-1]+logQ[i-1];
      // block j ends at i
      const s=i-len;
      if(s>=0){
        let ok=true;
        for(let t=s;t<i;t++) if(line[t]===EMPTY){ ok=false; break; }
        if(ok){
          const blockW=preP[i]-preP[s];
          if(j===1){
            if(alpha[s]!==NEG) v=lse(v, alpha[s]+blockW);
          } else if(s>=1 && line[s-1]!==FILLED && alpha[(j-1)*W+s-1]!==NEG){
            v=lse(v, alpha[(j-1)*W+s-1]+logQ[s-1]+blockW);
          }
        }
      }
      alpha[j*W+i]=v;
    }
  }
  const total=alpha[k*W+L];
  if(total===NEG || total<-1e90) return null;
  // beta[j][i]: log weight of placing blocks j..k-1 in cells [i,L)
  const beta=new Float64Array((k+1)*W).fill(NEG);
  beta[k*W+L]=0;
  for(let i=L-1;i>=0;i--){
    if(line[i]===FILLED) beta[k*W+i]=NEG;
    else beta[k*W+i]=beta[k*W+i+1]===NEG?NEG:beta[k*W+i+1]+logQ[i];
  }
  for(let j=k-1;j>=0;j--){
    const len=clue[j];
    beta[j*W+L]=NEG;
    for(let i=L-1;i>=0;i--){
      let v=NEG;
      if(line[i]!==FILLED && beta[j*W+i+1]!==NEG) v=beta[j*W+i+1]+logQ[i];
      const e=i+len;
      if(e<=L){
        let ok=true;
        for(let t=i;t<e;t++) if(line[t]===EMPTY){ ok=false; break; }
        if(ok){
          const blockW=preP[e]-preP[i];
          if(j===k-1){
            if(beta[k*W+e]!==NEG) v=lse(v, beta[k*W+e]+blockW);
          } else if(e<L && line[e]!==FILLED && beta[(j+1)*W+e+1]!==NEG){
            v=lse(v, beta[(j+1)*W+e+1]+logQ[e]+blockW);
          }
        }
      }
      beta[j*W+i]=v;
    }
  }
  // marginal log-odds per cell
  const out=new Float64Array(L);
  for(let c=0;c<L;c++){
    if(line[c]===FILLED){ out[c]=1e9; continue; }
    if(line[c]===EMPTY){ out[c]=-1e9; continue; }
    // log P(filled) = logsumexp over blocks j, starts s covering c of alpha_before + blockW + beta_after
    // log P(empty) = alpha[j][c] + logQ[c] + beta[j][c+1] summed over j
    let lf=NEG, le=NEG;
    for(let j=0;j<=k;j++){
      const a=alpha[j*W+c], b=beta[j*W+c+1];
      if(a!==NEG && b!==NEG) le=lse(le, a+logQ[c]+b);
    }
    for(let j=0;j<k;j++){
      const len=clue[j];
      for(let s=Math.max(0,c-len+1); s<=c && s+len<=L; s++){
        let ok=true;
        for(let t=s;t<s+len;t++) if(line[t]===EMPTY){ ok=false; break; }
        if(!ok) continue;
        const e=s+len;
        let before, after;
        if(j===0) before=alpha[s];
        else { if(s<1 || line[s-1]===FILLED) continue; before=alpha[j*W+s-1]+logQ[s-1]; }
        if(j===k-1) after=beta[k*W+e];
        else { if(e>=L || line[e]===FILLED) continue; after=beta[(j+1)*W+e+1]+logQ[e]; }
        if(before===NEG || after===NEG) continue;
        lf=lse(lf, before+(preP[e]-preP[s])+after);
      }
    }
    // note: lf/le as computed are log weights (not normalized by total separately? alpha+beta both include full-line weights, so lf and le are log of (total * marginal)?? 
    // alpha[j][c] includes weights of cells [0,c), beta[j][c+1] includes [c+1,L), plus logQ[c] => total weight of placements where c empty. Similarly lf. So marginal = exp(lf)/(exp(lf)+exp(le)), logodds = lf-le.
    out[c]=lf-le;
  }
  return out;
}

// ---------- v2: loopy belief propagation + BP-guided trail DFS ----------
// Belief propagation over the row/col factor graph (log-domain forward/backward
// per line, extrinsic messages, damping 0.5, 40 iterations, fixed work count).
// Cells with belief >0.99 / <0.01 are fixed, line-solved, then finished with
// the trail DFS below. Deterministic: fixed iteration count, no wall clock.

function runBP(puzzle, iters, damp){
  const {width:W,height:H,rows,cols}=puzzle;
  const rowMsg=new Float64Array(W*H), colMsg=new Float64Array(W*H);
  const lineR=new Int8Array(Math.max(W,H)), lineC=new Int8Array(Math.max(W,H));
  const priorR=new Float64Array(Math.max(W,H)), priorC=new Float64Array(Math.max(W,H));
  for(let it=0; it<iters; it++){
    for(let y=0;y<H;y++){
      for(let x=0;x<W;x++){ lineR[x]=0; priorR[x]=colMsg[y*W+x]; }
      const post=weightedMarginals(lineR.subarray(0,W), rows[y], priorR.subarray(0,W));
      if(!post) return null;
      for(let x=0;x<W;x++){ const extr=Math.max(-30, Math.min(30, post[x]-colMsg[y*W+x])); rowMsg[y*W+x]=(1-damp)*rowMsg[y*W+x]+damp*extr; }
    }
    for(let x=0;x<W;x++){
      for(let y=0;y<H;y++){ lineC[y]=0; priorC[y]=rowMsg[y*W+x]; }
      const post=weightedMarginals(lineC.subarray(0,H), cols[x], priorC.subarray(0,H));
      if(!post) return null;
      for(let y=0;y<H;y++){ const extr=Math.max(-30, Math.min(30, post[y]-rowMsg[y*W+x])); colMsg[y*W+x]=(1-damp)*colMsg[y*W+x]+damp*extr; }
    }
  }
  const belief=new Float64Array(W*H);
  for(let i=0;i<W*H;i++) belief[i]=1/(1+Math.exp(-(rowMsg[i]+colMsg[i])));
  return belief;
}

function solveBP(puzzle, nodeLimit){
  const belief=runBP(puzzle, 40, 0.5);
  if(!belief) return null;
  const W=puzzle.width, H=puzzle.height;
  const grid=new Int8Array(W*H);
  for(let i=0;i<W*H;i++){ if(belief[i]>0.99) grid[i]=FILLED; else if(belief[i]<0.01) grid[i]=EMPTY; }
  const r=lineSolve(puzzle, grid, 1000000);
  if(r.status==='solved') return grid;
  if(r.status==='contradiction') return null;
  const s=new TrailSolver(puzzle,{nodeLimit, lineBranchCap:64});
  s.belief=belief;
  s.loadGrid(grid);
  const st=s.propagate();
  if(st==='solved') return s.grid;
  if(st==='contradiction') return null;
  s.baseTrail=s.trailLen;
  return s.searchTrail(nodeLimit);
}

// ---------- v3: A* Hamming-ball repair ----------
// Last-resort fallback for puzzles the BP+DFS and v1 solver cannot solve.
// Starts from the BP argmax grid (damping 0.8) and searches flip sets F (cells
// flipped away from the argmax) with A*: f = |F| + max(ceil(totalCost/2),
// max(rowCostSum, colCostSum)). Branch: pick the max-cost bad line and try its
// valid placements within DCAP flips that agree with F. Only attempted when the
// argmax is already close (total min-flip cost <= 12); otherwise the search
// space is too large (practice i008: cost 18, stalls at cost 2). Deterministic:
// fixed BP iterations and a counted expansion cap, never wall clock.
const MF_MAXK=27, MF_MAXL=73;
const mfDP=new Float64Array(MF_MAXK*MF_MAXL);
const mfPZ=new Float64Array(MF_MAXL);
function minFlipsFast(line, clue){
  const L=line.length, k=clue.length;
  const INF=1e9, W=L+1;
  for(let i=0;i<L;i++) mfPZ[i+1]=mfPZ[i]+(line[i]===0?1:0);
  const dp=mfDP;
  for(let j=0;j<=k;j++) for(let i=0;i<=L;i++) dp[j*W+i]=INF;
  dp[0]=0;
  for(let i=1;i<=L;i++) dp[i]=dp[i-1]+(line[i-1]===1?1:0);
  for(let j=1;j<=k;j++){
    const len=clue[j-1];
    dp[j*W]=INF;
    for(let i=1;i<=L;i++){
      let v=INF;
      if(dp[j*W+i-1]<INF) v=dp[j*W+i-1]+(line[i-1]===1?1:0);
      const s=i-len;
      if(s>=0){
        const cost=mfPZ[i]-mfPZ[s];
        let prev;
        if(j===1) prev=dp[s];
        else if(s>=1) prev=dp[(j-1)*W+s-1]+(line[s-1]===1?1:0);
        else prev=INF;
        if(prev<INF && prev+cost<v) v=prev+cost;
      }
      dp[j*W+i]=v;
    }
  }
  return dp[k*W+L];
}
// Enumerate placements of `line` (0/1 current values) with clue, within Hamming
// distance <= dmax, agreeing with `fixed` (-1 free else required 0/1).
function enumPlacementsWithin(line, clue, fixed, dmax, cap){
  const L=line.length, k=clue.length;
  const INF=1e9;
  const suf=[];
  for(let j=0;j<=k;j++) suf.push(new Float64Array(L+1).fill(INF));
  let acc=0;
  suf[k][L]=0;
  for(let i=L-1;i>=0;i--){
    if(fixed[i]===1){ suf[k][i]=INF; }
    else { acc += line[i]===1?1:0; suf[k][i]=acc; }
  }
  for(let j=k-1;j>=0;j--){
    const len=clue[j];
    suf[j][L]=INF;
    for(let i=L-1;i>=0;i--){
      let best=INF;
      if(fixed[i]!==1){
        const c=(line[i]===1?1:0)+suf[j][i+1];
        if(c<best) best=c;
      }
      const e=i+len;
      if(e<=L){
        let ok=true, bc=0;
        for(let t=i;t<e;t++){ if(fixed[t]===0){ ok=false; break; } if(line[t]===0) bc++; }
        if(ok){
          if(j===k-1){
            const c=bc+suf[k][e];
            if(c<best) best=c;
          } else if(e<L && fixed[e]!==1){
            const c=bc+(line[e]===1?1:0)+suf[j+1][e+1];
            if(c<best) best=c;
          }
        }
      }
      suf[j][i]=best;
    }
  }
  const out=[];
  const cur=new Uint8Array(L);
  function rec(j, pos, dist){
    if(out.length>=cap) return;
    if(dist+suf[j][pos]>dmax) return;
    if(j===k){
      for(let t=pos;t<L;t++) cur[t]=0;
      out.push(cur.slice()); return;
    }
    if(pos<L && fixed[pos]!==1){
      const nd=dist+(line[pos]===1?1:0);
      if(nd+suf[j][pos+1]<=dmax){ cur[pos]=0; rec(j, pos+1, nd); }
    }
    const len=clue[j], e=pos+len;
    if(e<=L){
      let ok=true, bc=0;
      for(let t=pos;t<e;t++){ if(fixed[t]===0){ ok=false; break; } if(line[t]===0) bc++; }
      if(ok){
        if(j===k-1){
          if(dist+bc+suf[k][e]<=dmax){
            for(let t=pos;t<e;t++) cur[t]=1;
            rec(k, e, dist+bc);
            for(let t=pos;t<e;t++) cur[t]=0;
          }
        } else if(e<L && fixed[e]!==1){
          const nd=dist+bc+(line[e]===1?1:0);
          if(nd+suf[j+1][e+1]<=dmax){
            for(let t=pos;t<e;t++) cur[t]=1;
            cur[e]=0;
            rec(j+1, e+1, nd);
            for(let t=pos;t<e;t++) cur[t]=0;
          }
        }
      }
    }
    if(out.length>=cap) return;
  }
  rec(0,0,0);
  return out;
}

function repairAStar(puzzle, opts={}){
  const costGate=opts.costGate??12;
  const dcap=opts.dcap??2;
  const fmax=opts.fmax??30;
  const expCap=opts.expCap??15000;
  const belief=runBP(puzzle, 40, 0.8);
  if(!belief) return null;
  const {width:W,height:H,rows,cols}=puzzle;
  const g0=new Uint8Array(W*H);
  for(let i=0;i<g0.length;i++) g0[i]=belief[i]>=0.5?1:0;
  const lineR=new Uint8Array(W), lineC=new Uint8Array(H);
  const rowCostOfGrid=(grid,y)=>{ for(let x=0;x<W;x++) lineR[x]=grid[y*W+x]; return minFlipsFast(lineR.subarray(0,W), rows[y]); };
  const colCostOfGrid=(grid,x)=>{ for(let y=0;y<H;y++) lineC[y]=grid[y*W+x]; return minFlipsFast(lineC.subarray(0,H), cols[x]); };
  const rootRC=new Uint8Array(H), rootCC=new Uint8Array(W);
  let rootTotal=0, rootRS=0, rootCS=0;
  for(let y=0;y<H;y++){ rootRC[y]=rowCostOfGrid(g0,y); rootTotal+=rootRC[y]; rootRS+=rootRC[y]; }
  for(let x=0;x<W;x++){ rootCC[x]=colCostOfGrid(g0,x); rootTotal+=rootCC[x]; rootCS+=rootCC[x]; }
  if(rootTotal>costGate) return null;
  const hOf=(flips,total,rs,cs)=>flips+Math.max(Math.ceil(total/2), Math.max(rs,cs));
  const heap=[];
  const hless=(a,b)=> a.f<b.f || (a.f===b.f && (a.total<b.total || (a.total===b.total && a.flips<b.flips)));
  const hpush=(n)=>{ heap.push(n); let i=heap.length-1; while(i>0){ const par=(i-1)>>1; if(!hless(heap[i],heap[par])) break; const t=heap[i]; heap[i]=heap[par]; heap[par]=t; i=par; } };
  const hpop=()=>{ const top=heap[0], last=heap.pop(); if(heap.length){ heap[0]=last; let i=0; for(;;){ const l=2*i+1, r=l+1; let m=i; if(l<heap.length && hless(heap[l],heap[m])) m=l; if(r<heap.length && hless(heap[r],heap[m])) m=r; if(m===i) break; const t=heap[i]; heap[i]=heap[m]; heap[m]=t; i=m; } } return top; };
  const mask=new Uint8Array(W*H);
  const lineBuf=new Uint8Array(Math.max(W,H));
  const fixedBuf=new Int8Array(Math.max(W,H));
  const seen=new Set();
  let expansions=0, solved=null;
  const root={f:hOf(0,rootTotal,rootRS,rootCS), flips:0, total:rootTotal, rs:rootRS, cs:rootCS, fa:[], rc:rootRC, cc:rootCC};
  hpush(root); seen.add('');
  while(heap.length){
    const N=hpop();
    expansions++;
    if(expansions>expCap) break;
    if(N.total===0){ solved=N; break; }
    for(const c of N.fa) mask[c]=1;
    let bi=-1, bIsRow=true, bCost=-1;
    for(let y=0;y<H;y++) if(N.rc[y]>bCost){ bCost=N.rc[y]; bi=y; bIsRow=true; }
    for(let x=0;x<W;x++) if(N.cc[x]>bCost){ bCost=N.cc[x]; bi=x; bIsRow=false; }
    if(bCost<=0){ for(const c of N.fa) mask[c]=0; continue; }
    const L=bIsRow?W:H;
    const clue=bIsRow?rows[bi]:cols[bi];
    for(let i=0;i<L;i++){
      const c=bIsRow? bi*W+i : i*W+bi;
      lineBuf[i]=g0[c]^mask[c];
      fixedBuf[i]= mask[c]? lineBuf[i] : -1;
    }
    const pls=enumPlacementsWithin(lineBuf.subarray(0,L), clue, fixedBuf.subarray(0,L), dcap, 64);
    for(const pl of pls){
      const changed=[];
      for(let i=0;i<L;i++) if(pl[i]!==lineBuf[i]) changed.push(bIsRow? bi*W+i : i*W+bi);
      if(changed.length===0) continue;
      const nfa=N.fa.concat(changed); nfa.sort((a,b)=>a-b);
      const key=nfa.join(',');
      if(seen.has(key)) continue;
      const nrc=N.rc.slice(), ncc=N.cc.slice();
      let ntotal=N.total, nrs=N.rs, ncs=N.cs;
      if(bIsRow){ ntotal-=nrc[bi]; nrs-=nrc[bi]; nrc[bi]=0; }
      else { ntotal-=ncc[bi]; ncs-=ncc[bi]; ncc[bi]=0; }
      for(const c of changed){
        if(bIsRow){
          const x=c%W;
          ntotal-=ncc[x]; ncs-=ncc[x];
          for(let y=0;y<H;y++){ const cc2=y*W+x; lineC[y]=g0[cc2]^mask[cc2]^(cc2===c?1:0); }
          const v=minFlipsFast(lineC.subarray(0,H), cols[x]);
          ncc[x]=v; ntotal+=v; ncs+=v;
        } else {
          const y=(c/W)|0;
          ntotal-=nrc[y]; nrs-=nrc[y];
          for(let x=0;x<W;x++){ const cc2=y*W+x; lineR[x]=g0[cc2]^mask[cc2]^(cc2===c?1:0); }
          const v=minFlipsFast(lineR.subarray(0,W), rows[y]);
          nrc[y]=v; ntotal+=v; nrs+=v;
        }
      }
      const nflips=nfa.length;
      const f=hOf(nflips, ntotal, nrs, ncs);
      if(f>fmax) continue;
      if(ntotal===0){ solved={f, flips:nflips, total:0, rs:nrs, cs:ncs, fa:nfa, rc:nrc, cc:ncc}; break; }
      seen.add(key);
      hpush({f, flips:nflips, total:ntotal, rs:nrs, cs:ncs, fa:nfa, rc:nrc, cc:ncc});
    }
    for(const c of N.fa) mask[c]=0;
    if(solved) break;
  }
  if(!solved) return null;
  const grid=new Int8Array(W*H);
  for(let i=0;i<W*H;i++) grid[i]=g0[i]===1?FILLED:EMPTY;
  for(const c of solved.fa) grid[c]= grid[c]===FILLED?EMPTY:FILLED;
  return verify(puzzle, grid) ? grid : null;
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
  return 15000;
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
  const side = Math.max(puzzle.width, puzzle.height);
  let grid = solveBP(puzzle, side >= 60 ? 20000 : 50000);
  if(!grid || !verify(puzzle, grid)){
    const r = makeSolver(puzzle, { budget: budgetFor(puzzle), smartProbe: true, smartCap: 1000000 });
    grid = (r.solution && verify(puzzle, r.solution)) ? r.solution : null;
  }
  if(!grid){
    grid = repairAStar(puzzle) ?? new Int8Array(puzzle.width*puzzle.height);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), gridText(puzzle, grid));
}
