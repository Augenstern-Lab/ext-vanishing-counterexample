/* Exact auxiliary certificates for the quartic construction.
 * Runs with stock Node.js. No rank claim is based on a floating approximation.
 * Modular ranks give lower bounds in characteristic zero. Upper bounds are
 * target dimensions or the explicit trace relations proved in the paper.
 */
"use strict";
const prime = 1000003;
function verify(test, what) { if (!test) throw new Error(what); }
for(let i=2;i*i<=prime;i++)verify(prime%i!==0,"primality");
function mod(x) {
    verify(Number.isSafeInteger(x), "unsafe modular intermediate");
    x%=prime;
    return x<0?x+prime:x;
}
function inverse(x) {
    let y=1;
    for(let p=prime-2;p>0;p=Math.floor(p/2)){
        if(p%2)y=mod(y*x);
        x=mod(x*x);
    }
    return y;
}
function rank(rows) {
    const piv=[];
    let result=0;
    for(const row of rows){
        const z=Array.from(row,mod);
        for(let j=0;j<z.length;j++){
            if(!z[j])continue;
            if(!piv[j]){
                const c=inverse(z[j]);
                for(let h=j;h<z.length;h++)z[h]=mod(z[h]*c);
                piv[j]=z; result++;
                break;
            }
            let c=z[j];
            for(let h=j;h<z.length;h++)z[h]=mod(z[h]-c*piv[j][h]);
        }
    }
    return result;
}
function tensor(row,b) {
    const out=[];
    for(const x of row)for(const y of b)out.push(mod(x*y));
    return out;
}
function triple(j) {
    return [1,mod(j),mod(j**5)];
}
function evaluations(j,a) {
    const l=[[-j,1,0],[-mod(j**5),0,1]];
    let rows=[triple(j)];
    for(let m=0;m<a;m++)
        rows=rows.flatMap(row=>l.map(x=>tensor(row,x)));
    return rows;
}
function evrank(js,a,parity=0) {
    let rows=js.flatMap(j=>evaluations(j,a));
    if(parity) {
        verify(a===2,"special signs only for a=2");
        rows=rows.map(row=>{
            let reduced=[];
            for(let k=0;k<3;k++)for(let i=0;i<3;i++)
                for(let j=parity===1?i:i+1;j<3;j++)
                    reduced.push(mod(row[k*9+i*3+j]+parity*row[k*9+j*3+i]));
            return reduced;
        });
    }
    return rank(rows);
}
const N=63,s=64,b=1323;
const S=x=>x*(x+1)/2, A=x=>x*(x-1)/2, C=x=>x*(x-1)*(x-2)/6;
const d=s+C(s+2), D=N*d, e=b*(b+1)/3, f=N*s*(s+1), H=b*b, y=e-3*b;
const n=4+e+f+H;
verify(d===45824 && D-f===b*(3*b-1)/2 && n===2596297,"parameters");
const all=Array.from({length:N},(_,i)=>i+1);
const groups=Array.from({length:7},(_,g)=>all.filter(j=>Math.floor((j-1)/9)!==g));
// A cyclic allocation of block rows gives a fixed list of blocks for
// each label in Y. Between consecutive breakpoints this list is constant.
function schedules(js,rowsPerBlock,mode) {
    verify(rowsPerBlock<y,"a label must not repeat in a block");
    const cuts=new Set([0,y]);
    for(let k=0;k<=js.length;k++)cuts.add((k*rowsPerBlock)%y);
    const cutsSorted=Array.from(cuts).sort((a,b)=>a-b), out=[];
    let total=0;
    for(let p=1;p<cutsSorted.length;p++){
        const start=cutsSorted[p-1],stop=cutsSorted[p], blocks=[];
        for(let r=start;r<rowsPerBlock*js.length;r+=y)
            blocks.push(js[Math.floor(r/rowsPerBlock)]);
        total+=blocks.length*(stop-start);
        let ranks;
        if(mode==="inject"){
            ranks=[evrank(blocks,0),evrank(blocks,1)];
            verify(ranks[0]===3&&ranks[1]===8,"low rank after deletion");
        } else {
            ranks=[evrank(blocks,2),evrank(blocks,2,1),evrank(blocks,2,-1)];
            verify(ranks[0]===4*blocks.length&&ranks[1]===3*blocks.length&&ranks[2]===blocks.length,"degree two does not cover");
        }
        out.push({start,stop,blocks,ranks});
    }
    verify(total===js.length*rowsPerBlock,"allocation");
    return out;
}
const explicitRanks=[all,...groups].map(js=>{
    const r=[0,1,2,3].map(a=>evrank(js,a));
    const signs=[evrank(js,2,1),evrank(js,2,-1)];
    verify(String(r)==="3,8,21,54"&&String(signs)==="15,6","trace tests");
    return {size:js.length,r,signs};
});
const lowSchedules=groups.map(js=>schedules(js,d-2*b,"inject"));
const highSchedule=schedules(all,d,"surject");
const tests={
  bLessThanD:d-2*b,
  roomAfterNineDeletions:(N-9)*(d-2*b)-4*y,
  fivePoints:5*y-D,
  middleLayer:y-N*(d-C(s-2)),
  pairProjection:b-2*s,
  groupedProjection:b-14*s,
  groupIndependentCubics:d-s-2*b,
  isotropicLarge:A(b)-3*f,
  isotropicSmallTimesFour:b-1-8*s
};
for(const key in tests)verify(tests[key]>0,key);
// Check all ranks below 2b, with a=floor(r/2) minimizing the lower bound.
// At r>=2b the minimum is A(b).
let minSlack=Infinity,arg=null;
for(let r=1;r<2*b;r++){
    const a=Math.floor(r/2),loss=(b-a)*(r-a)+A(a);
    const upper=Math.min(3*f,2*s*r);
    if(loss-upper<minSlack){ minSlack=loss-upper;arg=r; }
    verify(loss>upper&&4*loss>=r*(b-1),"isotropic incidence");
}
const j2=[3*f,f], j3=[6*H-3*e,3*H-3*e], j4=[15,6];
const v=[3*D,D],delta=[S(b)-3*f,A(b)-f];
for(let i=0;i<2;i++) verify(j3[i]-v[i]===delta[i]&&delta[i]>0,"perfect pairing");
const sum=a=>a.reduce((x,y)=>x+y,0);
const Jlength=sum(j2)+sum(j3)+sum(j4);
const gradedUpper=[b*b,4*D,21,0];
const K=[b,2*f,3*H-e,8];
verify(sum(gradedUpper)===Jlength&&sum(K)===2*n,"tensor length checks");
const ext3=b*(b*e-2*f-2*n)+Jlength;
verify(ext3===1014439130292,"third extension lower bound");
const variableCounts={
 u:2*b*D, eta:y*D, Xi:b*b*y*27
};
for(const value of Object.values(variableCounts))verify(Number.isSafeInteger(value),"parameter counts");
verify(e*e>4*n && e*b>6*n, 'higher degrees');
const summary={
 parameters:{N,s,b,d,D,e,f,H,y,length:n,type:3},variableCounts,
 inequalities:tests,incidence:{minSlack,arg},
 schedules:{highIntervals:highSchedule.length,lowIntervals:lowSchedules.map(x=>x.length)},
 traceRanks:explicitRanks,
 K, J:{j2,j3,j4,v,delta,Jlength},
 tensorUpperByDegree:gradedUpper,ext3LowerBound:ext3
};
const certificate={summary,prime,highSchedule,lowSchedules};
console.log(JSON.stringify(typeof process!=="undefined"&&process.argv.includes("--full")?certificate:summary,null,2));
