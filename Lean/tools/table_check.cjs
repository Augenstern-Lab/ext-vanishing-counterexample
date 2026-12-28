/* Optional exact checks on the research project's lookup table.
   This file is outside the Lean proof. The reference formulas follow
   Explicit.lean, CorrectionPoly.lean and Perazzo.lean on the full shape. */
'use strict';
const fs = require('node:fs');
const {createHash} = require('node:crypto');
const path = require('node:path');
const assert = require('node:assert/strict');
const source = fs.existsSync(path.join(__dirname,'quartic_table.js')) ?
    path.join(__dirname,'quartic_table.js') :
    path.join(__dirname,'../../experiments/quartic_table.js');
const {full, rational} = require(source);
const n = 2596297n, M = n ** 4n, b = 1323, y = 579915, d = 45824;
const nu = 2*b*2886912, ny = y*2886912;
const idxU = (j,v,h,r) => (j*1323*2+v*2+h)*d+r;
const idxY = (j,v,r) => nu+(j*579915+v)*d+r;
const idxXi = (v,w,l,i,j,r) => nu+ny+((v*1323+w)*579915+l)*27+r*9+i*3+j;
assert.equal(rational.dimension, Number(n));
assert.equal(rational.denominator,8);
assert.equal(BigInt(rational.d0), 2n*M+1n);
assert.equal(BigInt(rational.log10_z0),80n*M);
assert.equal(idxU(62,b-1,1,d-1)+1,nu);
assert.equal(idxY(62,y-1,d-1)+1,nu+ny);
assert.equal(idxXi(b-1,b-1,y-1,2,2,2)+1,full.parameters);
assert(Number.isSafeInteger(full.parameters));

const triples = new Map();
const key = (...a) => a.sort((x,y)=>x-y).join(',');
let pos = 64;
for(let x=0;x<64;x++) for(let z=x;z<64;z++) for(let w=z;w<64;w++){
  assert.equal(full.zIndex(z,w,x),pos);
  triples.set(key(x,z,w),pos++);
}
assert.equal(pos,d);
const basis = {};
for(const el of full.basis()) basis[el[0]] = (basis[el[0]]||0)+1;
assert.deepEqual(basis,{one:1,q:3*b,y,p:131040,d:131040,B:8*b,C:3*y,s:3});
assert.equal(Object.values(basis).reduce((x,y)=>x+y,0),full.dim);

function collect(terms) {
  const m = new Map();
  for(const [c,...indices] of terms) {
    assert(indices.every(i=>Number.isSafeInteger(i)&&i>=0&&i<full.parameters));
    const k = key(...indices);
    m.set(k,(m.get(k)||0n)+BigInt(c));
  }
  return [...m].filter(([,c])=>c!==0n).sort(([a],[b])=>a.localeCompare(b));
}
let corrections = 0, products = 0;
function check(x,z,t,expected) {
  const e = collect(expected);
  assert.deepEqual(collect(full.coefficient(x,z,t)),e);
  assert.deepEqual(collect(full.image(x,t,z)),e);
}
// 8 times the projected elementary input tensor, without using
// the lookup program's two diagonal-update loops.
function projected(i,j,r,m,l,a) {
  const c = (s,t,u)=>Number(i===s&&j===t&&r===u);
  const left = t=>Number(i===r&&j===t);
  const right = t=>Number(j===r&&i===t);
  return 8*c(m,l,a) - Number(a===m)*(3*left(l)-right(l))
                    - Number(a===l)*(3*right(m)-left(m));
}
const I = [0,1,2];
for (const [v,w,l] of [[0,0,0],[0,b-1,y-1],[b-1,0,0],[b-1,b-1,y-1],[31,829,37821]]) {
  for (const i of I) for (const j of I) for (const r of I) {
    const expected = [];
    for (const m of I) for (const h of I) for (const a of I) {
      expected.push([projected(i,j,r,m,h,a),idxXi(v,w,l,m,h,a)]);
      expected.push([projected(j,i,r,m,h,a),idxXi(w,v,l,m,h,a)]);
    }
    check(['q',v,i],['q',w,j],['C',l,r],expected);
    corrections++;
  }
}
// Ordered linear and cubic inputs in all 63 blocks, including the
// diagonal convention for symmetric squares and repeated indices.
for(let j=0;j<63;j++) for(const h of [0,1]) for(const [v,l] of [[0,y-1],[b-1,0]]) {
  const u = r=>idxU(j,v,h,r), e = r=>idxY(j,l,r);
  for (const [a,c] of [[0,0],[0,63],[12,36],[63,63]]) {
    const x = ['q',v,h+1], z = ['y',l];
    const lin = a===c?[[8,u(a),e(a)]]:[[8,u(a),e(c)],[8,u(c),e(a)]];
    const cub = [];
    for(let i=0;i<64;i++){
      const r = triples.get(key(i,a,c));
      cub.push([8,u(i),e(r)],[8,u(r),e(i)]);
    }
    check(x,z,['p',j+1,a,c],lin);
    check(x,z,['d',j+1,a,c],cub);
    products += 2;
  }
}
console.log(JSON.stringify({
  table_sha256:createHash('sha256').update(fs.readFileSync(source)).digest('hex'),
  dimension:full.dim, parameter_count:full.parameters, basis_counts:basis,
  cubic_indices:triples.size, correction_checks:corrections, quadratic_checks:products,
  dual_action_checks:corrections+products, result:'MATCH'
},null,2));
