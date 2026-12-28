/* Independent integer check of selected interpolation minors.
 * Read the small JSON certificate. Build the matrices directly as
 * evaluations on tensor basis elements, without modular arithmetic.
 * Bareiss elimination returns the signed integer determinants.
 */
"use strict";
const data=require("../certificates/eight_blocks.json");
function determinant(A) {
    const n=A.length;
    let den=1n,sign=1n;
    for(let k=0;k<n-1;k++){
        let i=k;
        while(i<n&&A[i][k]===0n)i++;
        if(i===n)return 0n;
        if(i!==k){[A[i],A[k]]=[A[k],A[i]];sign=-sign;}
        const pivot=A[k][k];
        for(let row=k+1;row<n;row++){
           for(let col=k+1;col<n;col++){
             const w=pivot*A[row][col]-A[row][k]*A[k][col];
             if(w%den!==0n)throw Error("nonexact Bareiss division");
             A[row][col]=w/den;
           }
           A[row][k]=0n;
        }
        den=pivot;
    }
    return sign*A[n-1][n-1];
}
function vectors(i){
  const x=BigInt(i),y=x**5n;
  return [[1n,x,y],[-x,1n,0n],[-y,0n,1n]];
}
function allRows(a){
   let rows=[];
   function extend(vs,num,l){
      if(!num){ rows.push(vs);return; }
      for(const p of l)extend([...vs,p],num-1,l);
   }
   for(let j=1;j<=8;j++){
      const [p,v,w]=vectors(j);
      if(a<4)extend([p],a,[v,w]);
      else if(a===4||j<=6){
         const dirs=j<=5?[v,w]:[v.map((x,k)=>x+(1n<<BigInt(j-1))*w[k])];
         for(let d of dirs)extend([d,p],2,[v,w]);
      }
   }
   return rows;
}
function entry(list,col){
    let n=col-1,t=1n;
    for(let a=list.length-1;a>=0;a--){
        t*=list[a][n%3];n=Math.floor(n/3);
    }
    if(n)throw Error("column out of range");
    return t;
}
const determinants=data.minors.map(({rowIdx,cols,det},i)=>{
   let r=allRows(i);
   let M=rowIdx.map(h=>cols.map(c=>entry(r[h-1],c)));
   const value=determinant(M),p=BigInt(data.prime);
   if(value===0n||(value%p+p)%p!==BigInt(det))throw Error("determinant");
   return {size:cols.length,value:String(value),residue:det};
});
console.log(JSON.stringify(determinants,null,2));
