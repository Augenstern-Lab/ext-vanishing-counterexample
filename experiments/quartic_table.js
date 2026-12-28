/* A random-access multiplication table for the rational quartic example.
   Stock Node.js, no dependencies. All basis indices are zero-based except
   the block labels j=1,...,N in p and d. Integer coefficients are decimal strings. The list of terms uses a
   common denominator 8. A term [c,i,h] means c*p_i*p_h / 8, [c,i] means
   c*p_i / 8 and [c] means c/8. No giant integers need be expanded.
*/
"use strict";
function makeTable(N=63, blockSizes=64, b=1323, y=579915) {
  const C3=x=>x*(x-1)*(x-2)/6;
  const ss=[0,...(Array.isArray(blockSizes)?blockSizes:Array(N).fill(blockSizes))];
  if(ss.length!==N+1)throw Error("block count");
  const ds=ss.map(t=>t+C3(t+2)), head=Array(N+1).fill(0);
  for(let j=1;j<=N;j++)head[j]=head[j-1]+ds[j-1];
  const D=head[N]+ds[N],nu=2*b*D,ny=y*D;
  const dim=1+3*b+y+ss.reduce((v,t)=>v+t*(t+1),0)+8*b+3*y+3;
  const parameters=nu+ny+b*b*y*27;
  if(!Number.isSafeInteger(parameters)||parameters>Number.MAX_SAFE_INTEGER)
      throw Error("index range");
  const zero=["one"];
  function* basis(){
    yield zero;
    for(let v=0;v<b;v++)for(let i=0;i<3;i++)yield ["q",v,i];
    for(let a=0;a<y;a++)yield ["y",a];
    for(let j=1;j<=N;j++)for(const tag of ["p","d"])
      for(let r=0;r<ss[j];r++)for(let t=r;t<ss[j];t++)yield [tag,j,r,t];
    for(let v=0;v<b;v++)for(let i=0;i<3;i++)for(let h=0;h<3;h++)
      if(i!==2||h!==2)yield ["B",v,i,h];
    for(let l=0;l<y;l++)for(let i=0;i<3;i++)yield ["C",l,i];
    for(let i=0;i<3;i++)yield ["s",i];
  }
  // Cubic coordinates in lexicographic order of nondecreasing triples.
  function zIndex(a,i,h,s=ss[1]) {
    const [u,v,w]=[a,i,h].sort((x,y)=>x-y);
    return s+C3(s+2)-C3(s-u+2)+(v-u)*(2*s-u-v+1)/2+(w-v);
  }
  function alpha(j,i){return i===0?1:i===1?j:j**5}
  function qPart(q,j,r) {
    const d=ds[j];
    if(q[0]==="y")return [[1,nu+head[j]*y+q[1]*d+r]];
    const l=2*b*head[j]+q[1]*2*d+r;
    if(q[2]===0)return [[-j,l],[-(j**5),l+d]];
    return [[1,l+(q[2]-1)*d]];
  }
  // The expressions use BigInt coefficients internally, never giant exponents.
  function polynomial(){
    const z=new Map();
    return {
      add(c,...vars){
        const key=vars.sort((i,h)=>i-h).join(",");
        z.set(key,(z.get(key)||0n)+BigInt(c));
      },
      out(){
        const result=[];
        for(const [key,c] of z.entries())if(c!==0n){
          result.push([String(c),...(key?key.split(",").map(Number):[])]);
        }
        return result;
      }
    };
  }
  function mu(out,x,z,t,weight=1) {
    const [tag,j,i,h]=t,s=ss[j];
    function term(r,v){
       for(const [c,k] of qPart(x,j,r))for(const [a,l] of qPart(z,j,v))
          out.add(8n*BigInt(weight)*BigInt(c)*BigInt(a),k,l);
    }
    if(tag==="p"){
       term(i,h); if(i!==h)term(h,i);
    }else{
       for(let r=0;r<s;r++){
         const w=zIndex(r,i,h,s);
         term(r,w); term(w,r);
       }
    }
  }
  function cubic(out,k,inputs){
    const xs=inputs.filter(x=>x[0]==="q"), ys=inputs.filter(x=>x[0]==="y");
    if(xs.length!==2||ys.length!==1)return;
    function part(q,r){
      const [,v,i]=q,[,w,j]=r;
      const base=nu+ny+((v*b+w)*y+ys[0][1])*27;
      function xi(c,a,h,l){out.add(c,base+a*9+h*3+l)}
      xi(8,k,i,j);
      for(let h=0;h<3;h++){
        if(k===i){xi(-3,h,h,j);xi(1,h,j,h)}
        if(k===j){xi(1,h,h,i);xi(-3,h,i,h)}
      }
    }
    part(xs[0],xs[1]); part(xs[1],xs[0]);
  }
  function companion(t){
    return t[0]==="B"?["q",t[1],t[3]]:["y",t[1]];
  }
  function pairB(q,r,k) {
    if(r[0]==="C")return Number(q[0]==="y"&&q[1]===r[1]&&k===r[2]);
    if(q[0]!=="q"||q[1]!==r[1])return 0;
    return Number(k===r[2]&&q[2]===r[3])
            -Number(r[2]===r[3]&&k===2&&q[2]===2);
  }
  function degree(v){return ({one:0,q:1,y:1,p:2,d:2,B:3,C:3,s:4})[v[0]]}
  function check(v){
    function ix(a,n){return Number.isInteger(a)&&0<=a&&a<n}
    const [tag,i,h,l]=v;
    let ok=false;
    switch(tag){
      case "one": ok=v.length===1;break;
      case "q":ok=v.length===3&&ix(i,b)&&ix(h,3);break;
      case "y":ok=v.length===2&&ix(i,y);break;
      case "p":case "d":ok=v.length===4&&ix(i-1,N)&&ix(h,ss[i])&&ix(l,ss[i])&&h<=l;break;
      case "B":ok=v.length===4&&ix(i,b)&&ix(h,3)&&ix(l,3)&&h+l!==4;break;
      case "C":ok=v.length===3&&ix(i,y)&&ix(h,3);break;
      case "s":ok=v.length===2&&ix(i,3);break;
    }
    if(!ok)throw Error("invalid basis index "+JSON.stringify(v));
  }
  function coefficient(v,w,t){
    for(const arg of [v,w,t])check(arg);
    if(degree(v)>degree(w))[v,w]=[w,v];
    const a=degree(v),c=degree(w),r=degree(t),out=polynomial();
    if(a===0)return String(t)===String(w)?[["8"]]:[];
    if(a+c>r||a+c>4)return [];
    if(a===1&&c===1){
       if(r===2)mu(out,v,w,t);
       if(r===3)cubic(out,t[2],[v,w,companion(t)]);
    } else if(a===1&&c===2&&r===3){
       mu(out,v,companion(t),[w[0]==="p"?"d":"p",...w.slice(1)],alpha(w[1],t[2]));
    } else if(a===1&&c===3&&r===4){
       out.add(8*pairB(v,w,t[1]));
    } else if(a===2&&c===2&&r===4){
       if(v[0]!==w[0]&&String(v.slice(1))===String(w.slice(1)))
          out.add(8*alpha(w[1],t[1]));
    }
    return out.out();
  }
  function image(x,lambda,dualBasisOutput) {
    // Coordinate of x * lambda in E=Hom(R,k) at dualBasisOutput.
    return coefficient(x,dualBasisOutput,lambda);
  }
  return {basis,coefficient,image,dim,parameters,zIndex};
}
const full=makeTable(), reduced=makeTable(8,[60,60,60,60,60,60,47,27],387,48891);
const middle=makeTable(24,[...Array(9).fill(61),...Array(4).fill(62),65,...Array(10).fill(66)],807,214931);
function gapTable(gap){
  if(!Number.isInteger(gap)||Math.abs(gap)>2)throw Error("gap must be an integer in [-2,2]");
  const u=5*Math.max(gap,0),v=5*Math.max(-gap,0);
  const counts=[v,32-u-3*v,3*(u+v),31-3*u-v,u];
  return makeTable(63,counts.flatMap((m,i)=>Array(m).fill(62+i)),1323,579915+gap);
}
const flags=typeof process==="undefined"?[]:process.argv.slice(2).filter(a=>a.startsWith("--"));
if(flags.length>1)throw Error("choose one variant");
const opt=flags[0]||"";
const example=opt==="--eight"?reduced:opt==="--middle"?middle:
  /^--gap=-?[012]$/.test(opt)?gapTable(Number(opt.slice(6))):opt===""?full:null;
if(!example)throw Error("available variants: --eight, --middle, --gap=Z");
const n0=BigInt(example.dim), M=n0**4n;
const rational={
  dimension:example.dim,
  parameters:example.parameters,
  denominator:8,
  d0:String(2n*M+1n),
  log10_z0:String(80n*M),
  rule:"p_i = z0^(d0^i), indices start at zero. Each term [c,...indices] means c/8 times the product of the indicated p_i."
};
if(typeof module!=="undefined")module.exports={makeTable,example,rational,full,middle,reduced,gapTable};
if(typeof require!=="undefined"&&require.main===module){
  const args=process.argv.slice(2).filter(x=>!x.startsWith("--"));
  if(!args.length)console.log(JSON.stringify(rational,null,2));
  else {
    const kind=args.shift();
    if(!["coefficient","image"].includes(kind)||args.length!==3)throw Error(
       "usage: node quartic_table.js coefficient|image basis1 basis2 output"
    );
    const terms=example[kind](...args.map(x=>x.split(",").map((v,i)=>i?Number(v):v)));
    console.log(JSON.stringify({terms,...rational},null,2));
  }
}
