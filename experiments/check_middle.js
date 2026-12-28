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
const sizes=[...Array(9).fill(61),...Array(4).fill(62),65,...Array(10).fill(66)];
const b=807,N=sizes.length,e=b*(b+1)/3,y=e-3*b,H=b*b;
const C=t=>t*(t-1)*(t-2)/6, sum=a=>a.reduce((x,y)=>x+y,0);
const d=sizes.map(s=>s+C(s+2)),D=sum(d),f=sum(sizes.map(s=>s*(s+1)));
const groups=[[1,10,15,16],[2,11,17,18],[3,12,19,20],[4,13,21,22],[5,6,23,24],[7,8,9,14]];
const all=d.map((_,i)=>i+1);
const ev=[0,1,2,3].map(a=>evrank(all,a));
const remaining=groups.map(skip=>{
    const js=all.filter(j=>!skip.includes(j));
    return {omit:skip,rows:sum(js.map(j=>d[j-1]-2*b)),ranks:[0,1,2].map(a=>evrank(js,a))};
});
const tests={
    groupRank:b-2*sum(groups.map(g=>Math.max(...g.map(j=>sizes[j-1])))),
    localIndependence:Math.min(...d)-2*b-Math.max(...sizes),
    tsize:y-Math.max(...d),
    midControl:y-sum(sizes.map((s,j)=>d[j]-C(s-2))),
    five:5*y-D, four:Math.min(...remaining.map(j=>j.rows))-4*y,
    large:b*(b-1)/2-3*f,small:b-1-8*Math.max(...sizes)
};
verify(String(ev)==="3,8,21,54"&&remaining.every(x=>String(x.ranks)==="3,8,21"),"trace");
verify(D-f===b*(3*b-1)/2&&3*e===b*(b+1),"balance");
verify(groups.flat().sort((i,j)=>i-j).join(",")===all.join(","),"partition");
for(let k of Object.keys(tests))verify(tests[k]>0,k);
const result={prime,N,b,e,H,y,sizes,d,D,f,n:4+e+H+f,ev,tests,remaining};
console.log(JSON.stringify(result,null,2));