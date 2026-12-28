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
const ss=[60,60,60,60,60,60,47,27],N=8,b=387,H=b*b,e=b*(b+1)/3,y=e-3*b;
const C=x=>x*(x-1)*(x-2)/6,A=x=>x*(x-1)/2,P=x=>x*(x+1)/2,sum=xs=>xs.reduce((a,c)=>a+c,0);
const d=ss.map(s=>s+C(s+2)),D=sum(d),f=sum(ss.map(s=>s*(s+1))),r=d.map(d=>d-2*b);
const inc=ss.map((s,j)=>j<6?21000:j===6?15000:2028),low=r.map((n,i)=>n-inc[i]);
const full=[1,2,3,4,5,6,7,8];
function resrows(u){
    return full.flatMap(j=>{
        if(j>u)return [];
        const l=[[-j,1,0],[-(j**5),0,1]];
        const list=j<=5?l:[l[0].map((v,i)=>v+2**(j-1)*l[1][i])];
        return list.flatMap(v=>evaluations(j,2).map(row=>tensor(v,row)));
    });
}
function colored(s){
    const c=[0,1,2].map(t=>Math.floor((s+t)/3));
    let r=0;
    for(let i=0;i<3;i++)r+=C(c[i]+2)+P(c[i])*c[(i+2)%3];
    return r
}
const ev=[0,1,2,3].map(a=>evrank(full,a)),resrank=[rank(resrows(8)),rank(resrows(6))];
const res=[766,766,766,766,766,383,382,382];
const zeta=ss.map((s,i)=>d[i]-res[i]);
const summary={N,b,H,e,y,d,D,f,n:4+e+H+f,r,inc,low,hiY:sum(inc)/6,loY:sum(low)/4,coverage:ss.map(colored),
  ev,resrank,reserved:sum(res),rest:sum(zeta),zeta,
  middle:sum(ss.map((s,j)=>d[j]-C(s-2))),
  Jlength:b*b+4*D+21,delta:[P(b)-3*f,A(b)-f],budget:5*y-D,rankCost:8*Math.max(...ss)+1,rankCap:b+2*b/N};
// For the reduced construction with eight blocks.
// All structural maps are proved in the supplement. The only nonuniform
// interpolation ranks below can also be checked over the rationals.
function good(label,condition){ if(!condition)throw Error(label); }
good("balance",D===f+b*(3*b-1)/2&&3*e===b*(b+1));
good("trace test",String(ev)==="3,8,21,54");
good("reserved maps",String(resrank)==="52,44");
good("rows",D-5*y===13*382+11&&sum(res)===D-5*y&&sum(zeta)===5*y);
good("isotropy",P(b)>3*f&&A(b)>f&&N*(8*Math.max(...ss)+1)<b*(N+2));
good("power",b>=6*Math.max(...ss));
good("two Y lists",sum(inc)===6*23838&&sum(low)===4*25053&&23838+25053===y);
good("local rank",summary.middle<y);
function rankSchedules(counts,slots,copies,a,want){
    const cuts=new Set([0,slots]);
    let prefix=0;
    for(let n of counts){good("one block",n<=slots&&n>=0);prefix+=n;cuts.add(prefix%slots)}
    good("complete rows",prefix===slots*copies);
    const sorted=Array.from(cuts).sort((x,y)=>x-y);
    const result=[];
    for(let i=0;i<sorted.length-1;i++){
       const blocks=[];
       for(let m=0;m<copies;m++){
          let pos=sorted[i]+m*slots;
          let k=0;while(pos>=counts[k]){pos-=counts[k];k++}
          blocks.push(k+1);
       }
       const rk=evrank(blocks,a);
       good("schedule rank",rk===want);
       result.push({start:sorted[i],end:sorted[i+1],blocks,rk});
    }
    return result;
}
const schedule={
  rho2:rankSchedules(zeta,y,5,2,20),
  phi1a:rankSchedules(inc,23838,6,1,8),
  phi1b:rankSchedules(low,25053,4,1,8)
};
for(let j=0;j<N;j++){
    good("colors fit",inc[j]>=colored(ss[j])&&inc[j]<=r[j]);
    good("basis extension",2*b>=ss[j]&&d[j]>=2*b);
}
const fourTests=[];
for(let a=1;a<=5;a++)for(let p=a+1;p<=6;p++)for(let q=p+1;q<=7;q++)for(let v=q+1;v<=8;v++){
   good("frame",evrank([a,p,q,v],1)===8);
   fourTests.push([a,p,q,v]);
}
function covered(a,b,c){
   let ns=[0,0,0];for(let x of [a,b,c])ns[x]++;
   return ns.some((p,i)=>p===3||(p>=2&&ns[(i+2)%3]));
}
let colorCases=0;
for(let a=0;a<3;a++)for(let p=a;p<3;p++)for(let q=p;q<3;q++)for(let v=q;v<3;v++){
   const xs=[a,p,q,v];
   good("quartic cover",xs.some((_,i)=>covered(...xs.filter((_,k)=>i!==k))));
   colorCases++;
}
function witness(rows) {
    const basis=[],rowIdx=[],cols=[];
    let det=1;
    for(let i=0;i<rows.length;i++){
        const r=rows[i].map(mod);
        for(let k=0;k<basis.length;k++){
            const x=r[cols[k]];
            if(!x)continue;
            for(let j=0;j<r.length;j++)r[j]=mod(r[j]-x*basis[k][j]);
        }
        const h=r.findIndex(v=>v!==0);
        if(h<0)continue;
        const inv=inverse(r[h]);
        det=mod(det*r[h]);
        basis.push(r.map(v=>mod(inv*v)));
        rowIdx.push(i+1);cols.push(h);
    }
    return {rowIdx,cols:cols.map(c=>c+1),det};
}
const minors=[...([0,1,2,3].map(a=>witness(full.flatMap(j=>evaluations(j,a))))),witness(resrows(8)),witness(resrows(6))];

const output={minors,prime,summary,schedule,frameChecks:fourTests.length,colorCases};
console.log(JSON.stringify(output,null,2));
