import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const K=v=>typeof v=='string'&&v[0]=='\x01',th=s=>{throw s};
const D='\x01#DIV/0!',V='\x01#VALUE!',R='\x01#REF!',M='\x01#NAME?',A='\x01#N/A',U='\x01#NUM!',C='\x01#CIRC!';
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
let Q;
function parse(src){
const ts=[];let m,i=0;Q=[];
TOK.lastIndex=0;
while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push([...m]);
const op=v=>ts[i]?.[5]===v;
const bin=(n,o)=>()=>{let a=n();while(ts[i]&&o.includes(ts[i][5]))a=['b',ts[i++][5],a,n()];return a;};
const prim=()=>{
const t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const[p,q=p]=t[3].replaceAll('$','').split(':').map(at),g={c1:Math.min(p[0],q[0]),r1:Math.min(p[1],q[1]),c2:Math.max(p[0],q[0]),r2:Math.max(p[1],q[1])};Q.push(g);return['g',g,p===q];}
if(t[4]){const w=t[4].toUpperCase(),a=[];
if(!op('('))return['l',w==='TRUE'?true:w==='FALSE'?false:M];
for(i++;!op(')');op(',')&&i++)a.push(cmp());
i++;return['f',w,a];}
const e2=cmp();i++;return e2;
};
const un=()=>(op('-')||op('+')?['n',ts[i++][5],un()]:prim());
const pct=()=>{let a=un();for(;op('%');i++)a=['p',a];return a;};
const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return cmp();
}
const days=(y,m,d)=>Date.UTC(y,m-1,d)/864e5;
const civil=z=>{const d=new Date(z*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()];};
const EPOCH=days(1899,12,30);
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const T=v=>{
if(typeof v=='number')return v;
if(v==null)return 0;
if(typeof v=='boolean')return v?1:0;
const m=NT.exec(v);
return m?Number(m[1])/(m[2]?100:1):th(V);
};
const S=v=>v==null?'':typeof v=='string'?v:typeof v=='boolean'?(v?'TRUE':'FALSE'):String(Number(v.toPrecision(15)));
const H=v=>{
if(typeof v=='boolean')return v;
if(v==null)return false;
if(typeof v=='number')return v!==0;
const u=v.toUpperCase();
return u==='TRUE'?true:u==='FALSE'?false:th(V);
};
const f=v=>Number.isFinite(v)?v:th(U);
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const cr=(x,y)=>{if(typeof x=='string'){x=x.toLowerCase();y=y.toLowerCase();}return x<y?-1:x>y?1:0;};
const cmp=(x,y,o)=>{
if(x==null)x=typeof y=='number'?0:typeof y=='string'?'':false;
if(y==null)y=typeof x=='number'?0:typeof x=='string'?'':false;
const r=rk(x)!==rk(y)?rk(x)<rk(y)?-1:1:cr(x,y);
return{'=':r===0,'<>':r!==0,'<':r<0,'>':r>0,'<=':r<=0,'>=':r>=0}[o];
};
const each=(q,fn)=>{for(let r=q.r1;r<=q.r2;r++)for(let c=q.c1;c<=q.c2;c++)fn(c,r);};
function workbook(text){
const cells=new Map(),order=[];
for(const line of text.split('\n')){
if(!line)continue;
const[ref,s]=line.split('\t'),[c,r]=at(ref),x={};
if(s[0]==='='){x.ast=parse(s.slice(1));x.refs=Q;order.push(ref);}
else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
cells.set(r*32+c,x);
}
const adj=new Map();
for(const ref of order){
const[c,r]=at(ref),x=cells.get(r*32+c),s=new Set();
for(const q of x.refs)each(q,(cc,rr)=>{const y=cells.get(rr*32+cc);if(y&&y.ast)s.add(rr*32+cc);});
adj.set(r*32+c,s);
}
const cyc=new Set();
for(const k of adj.keys()){
let s=new Set,st=[...adj.get(k)];
while(st.length){
let j=st.pop();
if(j===k){cyc.add(k);break;}
if(!s.has(j)){s.add(j);st.push(...adj.get(j));}
}
}
const get=(c,r)=>{
const x=cells.get(r*32+c);
if(!x||!x.ast)return x?x.v:null;
if(cyc.has(r*32+c))th(C);
if(!('v' in x))x.v=ev(x.ast)??0;
return x.v;
};
const look=(v,q,t)=>{
let f2=-1,k=0;
L:for(let r=q.r1;r<=q.r2;r++)for(let c=q.c1;c<=q.c2;c++,k++){
let x;
try{x=get(c,r);}catch{x=null;}
if(x==null||typeof x!==typeof v)continue;
const o=cr(x,v);
if(!t){if(o===0)return k;}
else if(t>0){if(o<=0)f2=k;else break L;}
else{if(o>=0)f2=k;else break L;}
}
return f2;
};
const nums=a=>{
const o=[];
for(const n of a){
if(n[0]==='g'&&!n[2])each(n[1],(c,r)=>{const v=get(c,r);if(typeof v=='number')o.push(v);});
else o.push(T(ev(n)));
}
return o;
};
const ag=f=>a=>f(nums(a));
const B={
'+':(x,y)=>f(T(x)+T(y)),
'-':(x,y)=>f(T(x)-T(y)),
'*':(x,y)=>f(T(x)*T(y)),
'/':(x,y)=>f(T(x)/(T(y)||th(D))),
'^':(x,y)=>{const a=T(x),b=T(y);return a===0?(b?b<0?th(D):0:th(U)):f(Math.pow(a,b));},
'&':(x,y)=>S(x)+S(y),
};
const F={
SUM:ag(s=>f(s.reduce((x,y)=>x+y,0))),
AVERAGE:ag(s=>s.length?f(s.reduce((x,y)=>x+y,0)/s.length):th(D)),
MIN:ag(s=>s.length?Math.min(...s):0),
MAX:ag(s=>s.length?Math.max(...s):0),
COUNT:a=>{
let n=0;
for(const x of a){
if(x[0]==='g'&&!x[2])each(x[1],(c,r)=>{try{if(typeof get(c,r)==='number')n++;}catch{}});
else try{const v=ev(x);if(typeof v=='number'||typeof v=='boolean')n++;else if(typeof v=='string'){T(v);n++;}}catch{}
}
return n;
},
IF:a=>{
if(a.length<2||a.length>3)th(V);
return H(ev(a[0]))?ev(a[1]):a[2]?ev(a[2]):false;
},
VLOOKUP:a=>{
if(a.length<3||a.length>4)th(V);
const v=ev(a[0]);
if(v==null)th(A);
const q=a[1][0]==='g'?a[1][1]:null;
if(!q)th(V);
const c=Math.trunc(T(ev(a[2])));
const x=a[3]?H(ev(a[3])):true;
if(c<1)th(V);
if(c>q.c2-q.c1+1)th(R);
const k=look(v,{c1:q.c1,r1:q.r1,c2:q.c1,r2:q.r2},x?1:0);
if(k<0)th(A);
return get(q.c1+c-1,q.r1+k);
},
INDEX:a=>{
if(a.length<2||a.length>3)th(V);
const q=a[0][0]==='g'?a[0][1]:null;
if(!q)th(V);
let row=Math.trunc(T(ev(a[1]))),col;
if(a[2])col=Math.trunc(T(ev(a[2])));
else if(q.r1===q.r2&&q.c2>q.c1){col=row;row=1;}
else col=1;
if(row<1||col<1)th(V);
if(row>q.r2-q.r1+1||col>q.c2-q.c1+1)th(R);
return get(q.c1+col-1,q.r1+row-1);
},
MATCH:a=>{
if(a.length<2||a.length>3)th(V);
const v=ev(a[0]);
if(v==null)th(A);
const q=a[1][0]==='g'?a[1][1]:null;
if(!q)th(V);
let t=1;
if(a[2])t=Math.sign(Math.trunc(T(ev(a[2]))));
if(q.r1!==q.r2&&q.c1!==q.c2)th(A);
const k=look(v,q,t);
return k<0?th(A):k+1;
},
CONCAT:a=>{
let o='';
for(const n of a){
if(n[0]==='g'&&!n[2])each(n[1],(c,r)=>{o+=S(get(c,r));});
else o+=S(ev(n));
}
return o;
},
LEFT:a=>side(a,1),
RIGHT:a=>side(a,0),
LEN:a=>{if(a.length!==1)th(V);return S(ev(a[0])).length;},
DATE:a=>{
if(a.length!==3)th(V);
const y=Math.trunc(T(ev(a[0]))),m=T(ev(a[1])),d=T(ev(a[2]));
if(y<1900||y>9999)th(U);
const t=y*12+Math.trunc(m)-1,yy=Math.floor(t/12);
const s=days(yy,t-yy*12+1,1)+Math.trunc(d)-1-EPOCH;
if(s<61||s>2958465)th(U);
return s;
},
YEAR:a=>part(a,0),
MONTH:a=>part(a,1),
DAY:a=>part(a,2),
};
const side=(a,left)=>{
if(a.length<1||a.length>2)th(V);
const t=S(ev(a[0]));
let n=1;
if(a[1])n=Math.trunc(T(ev(a[1])));
if(n<0)th(V);
return left?t.slice(0,n):n?t.slice(-n):'';
};
const part=(a,k)=>{
if(a.length!==1)th(V);
const s=Math.floor(T(ev(a[0])));
if(s<61||s>2958465)th(U);
return civil(s+EPOCH)[k];
};
function ev(n){
const[k,a,b,c]=n;
if(k==='l')return K(a)?th(a):a;
if(k==='g')return b?get(a.c1,a.r1):th(V);
if(k==='n')return a==='+'?ev(b):-T(ev(b));
if(k==='p')return T(ev(a))/100;
if(k==='f')return Object.hasOwn(F,a)?F[a](b):th(M);
const x=ev(b),y=ev(c);
return a==='&'?S(x)+S(y):'=<>'.includes(a[0])?cmp(x,y,a):B[a](x,y);
}
const fmt=v=>K(v)?v.slice(1):typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?(v?'TRUE':'FALSE'):String(v||0);
return order.map(ref=>{
let v;
try{v=get(at(ref)[0],at(ref)[1]);}catch(err){v=err;}
return`${ref}\t${fmt(v)}\n`;
}).join('');
}
for(const id of readdirSync(I).sort()){
mkdirSync(join(O,id),{recursive:true});
writeFileSync(join(O,id,'values.txt'),workbook(readFileSync(join(I,id,'workbook.txt'),'utf8')));
}
