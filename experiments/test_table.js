/* Test the coordinate implementation on complete small tables.
 * Exact integer substitutions here do not serve to prove the Ext vanishings.
 * For the proof parameters only individual coefficients and index bounds
 * are evaluated. No matrix of the large algebra is built.
 */
"use strict";
const {makeTable,example,rational,full,middle,reduced}=require("./quartic_table.js");
function assert(test,s){if(!test)throw Error(s)}
function value(terms){
    let s=0n;
    for(let [c,...is] of terms){
        let t=BigInt(c);
        for(let i of is){
            let v=BigInt(i+1);
            t*=8n*((1n+v*11n+v*v*5n+v*v*v)%101n-50n);
        }
        s+=t;
    }
    assert(s%8n===0n,"integral specialization");
    return s/8n;
}
function coordinateCheck(s){
    const T=makeTable(4,s,2,3);
    let h=s;
    for(let i=0;i<s;i++)for(let j=i;j<s;j++)for(let k=j;k<s;k++){
        assert(T.zIndex(k,i,j)===h,"wrong cubic index");h++;
    }
    return h;
}
function tiny(N,s,b,y){
    const T=makeTable(N,s,b,y), B=Array.from(T.basis()),n=B.length;
    assert(n===T.dim,"basis count");
    let table=Array.from({length:n},()=>Array(n));
    let termsCount=0,nonzero=0;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
       let rows=[];
       for(let k=0;k<n;k++){
           const terms=T.coefficient(B[i],B[j],B[k]);
           for(const term of terms)for(const h of term.slice(1))assert(0<=h&&h<T.parameters,"variable index");
           termsCount+=terms.length;
           const x=value(terms);
           if(x)rows.push([k,x]);
       }
       nonzero+=rows.length;
       table[i][j]=rows;
       if(!i)assert(rows.length===1&&rows[0][0]===j&&rows[0][1]===1n,"identity");
       if(j<i)assert(String(rows)===String(table[j][i]),"commutativity");
    }
    let triples=0;
    const z=Array(n).fill(0n);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++){
       for(let [p,a] of table[i][j])for(let [q,v] of table[p][k])z[q]+=a*v;
       for(let [p,a] of table[j][k])for(let [q,v] of table[i][p])z[q]-=a*v;
       for(let q=0;q<n;q++)assert(z[q]===0n,"associativity at "+[i,j,k,q]);
       triples++;
    }
    return {N,s,b,y,n,termsCount,nonzero,triples};
}
const checkInput=[
  [["p",63,0,1],["d",63,0,1],["s",2]],
  [["q",1322,0],["q",1322,0],["p",63,63,63]],
  [["y",579914],["q",1322,2],["B",1322,1,0]],
  [["q",1322,2],["q",1322,2],["C",579914,2]],
  [["q",1322,2],["B",1322,1,1],["s",2]],
  [["q",0,0],["d",63,63,63],["B",0,2,0]]
];
const samples=checkInput.map(([v,w,t])=>{
    const coef=example.coefficient(v,w,t);
    for(const row of coef)for(let i of row.slice(1))assert(i>=0&&i<example.parameters,"full index");
    assert(String(coef)===String(example.image(v,t,w)),"dual action");
    return {v,w,t,coef};
});
assert(samples[0].coef[0][0]===String(8*63**5),"label");
assert(samples[4].coef[0][0]==="-8","trace basis");
assert(BigInt(rational.d0)===2n*2596297n**4n+1n,"radix");
function extreme(T,b,y,N,s){
    const high=T.coefficient(["q",b-1,2],["q",b-1,2],["C",y-1,2]);
    const ylast=T.coefficient(["y",y-1],["y",y-1],["d",N,s-1,s-1]);
    const ulast=T.coefficient(["q",b-1,2],["q",b-1,2],["d",N,s-1,s-1]);
    const last=z=>Math.max(...z.flatMap(t=>t.slice(1)));
    const got=[last(ulast),last(ylast),last(high)];
    assert(got[2]===T.parameters-1,"upper variable index");
    const D=(T.parameters-b*b*y*27)/(2*b+y);
    assert(got[0]===2*b*D-1&&got[1]===(2*b+y)*D-1,"upper map indices");
    return got;
}
const answer={rational,cubicSlots:coordinateCheck(64),tiny:[tiny(3,1,1,2),tiny(4,2,2,3),tiny(3,[1,2,3],1,3)],
    maxIndices:[extreme(full,1323,579915,63,64),extreme(middle,807,214931,24,66),extreme(reduced,387,48891,8,27)],samples};
console.log(JSON.stringify(answer,null,2));
