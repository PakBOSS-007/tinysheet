import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const{trunc:tr,floor:fl,min:mn,max:mx,pow:pw,sign:sg}=Math;
const K=v=>typeof v=='string'&&v[0]=='\x01',th=s=>{throw s};
const D='\x01#DIV/0!',V='\x01#VALUE!',R='\x01#REF!',M='\x01#NAME?',A='\x01#N/A',U='\x01#NUM!',C='\x01#CIRC!';
const at=s=>[s.charCodeAt(0)&31,+s.slice(1)];
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?)(?![\w.(])|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
let Q;
function parse(src){const ts=[];let m,i=0;Q=[];TOK.lastIndex=0;
while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push([...m]);
const op=v=>ts[i]?.[5]===v;
const bin=(n,o)=>()=>{let a=n();while(ts[i]&&o.includes(ts[i][5]))a=['b',ts[i++][5],a,n()];return a;};
const prim=()=>{const t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){const[p,q=p]=t[3].replaceAll('$','').split(':').map(at),g=[mn(p[0],q[0]),mn(p[1],q[1]),mx(p[0],q[0]),mx(p[1],q[1])];Q.push(g);return['g',g,p===q];}
if(t[4]){const w=t[4].toUpperCase(),a=[];
if(!op('('))return['l',{'TRUE':true,'FALSE':false}[w]??M];
for(i++;!op(')');op(',')&&i++)a.push(cmp());i++;return['f',w,a];}
const e=cmp();i++;return e;};
const un=()=>(op('-')||op('+')?['n',ts[i++][5],un()]:prim());
const pct=()=>{let a=un();for(;op('%');i++)a=['p',a];return a;};
const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return cmp();}
const EPOCH=Date.UTC(1899,11,30)/864e5;
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const T=v=>{if(typeof v=='number')return v;if(v==null)return 0;if(typeof v=='boolean')return v?1:0;const m=NT.exec(v);return m?+m[1]/(m[2]?100:1):th(V);};
const S=v=>v==null?'':typeof v=='string'?v:typeof v=='boolean'?(v?'TRUE':'FALSE'):''+ +v.toPrecision(15);
const H=v=>{if(typeof v=='boolean')return v;if(v==null)return false;if(typeof v=='number')return v!==0;const u=v.toUpperCase();return u==='TRUE'?true:u==='FALSE'?false:th(V);};
const f=v=>Number.isFinite(v)?v:th(U);
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const bl=v=>typeof v=='number'?0:typeof v=='string'?'':false;
const cr=(x,y)=>{if(typeof x=='string')x=x.toLowerCase(),y=y.toLowerCase();return x<y?-1:x>y?1:0;};
const cmp=(x,y,o)=>{if(x==null)x=bl(y);if(y==null)y=bl(x);const r=rk(x)!==rk(y)?rk(x)<rk(y)?-1:1:cr(x,y);return{'=':r===0,'<>':r!==0,'<':r<0,'>':r>0,'<=':r<=0,'>=':r>=0}[o];};
const each=(q,fn)=>{for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)fn(c,r);};
function workbook(text){
const cells=new Map(),order=[];
for(const line of text.split('\n')){if(!line)continue;const[ref,s]=line.split('\t'),[c,r]=at(ref),x={};if(s[0]==='='){x.ast=parse(s.slice(1));x.refs=Q;order.push(ref);}else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;cells.set(r*32+c,x);}
const nb=k=>{const x=cells.get(k),s=new Set();for(const q of x.refs)each(q,(cc,rr)=>{if(cells.get(rr*32+cc)?.ast)s.add(rr*32+cc);});return s;};
const cyc=new Set();
for(const ref of order){const[c,r]=at(ref),k=r*32+c;let s=new Set,st=[...nb(k)];while(st.length){let j=st.pop();if(j===k){cyc.add(k);break;}if(!s.has(j)){s.add(j);st.push(...nb(j));}}}
const get=(c,r)=>{const k=r*32+c,x=cells.get(k);if(!x||!x.ast)return x?x.v:null;if(cyc.has(k))th(C);if(!('v' in x))x.v=ev(x.ast)??0;return x.v;};
const look=(v,q,t)=>{let f2=-1,k=0;L:for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++,k++){let x;try{x=get(c,r);}catch{x=null;}if(x==null||typeof x!==typeof v)continue;const o=cr(x,v);if(!t){if(o===0)return k;}else{if(t*o<=0)f2=k;else break L;}}return f2;};
const nums=a=>{const o=[];for(const n of a){if(n[0]==='g')each(n[1],(c,r)=>{const v=get(c,r);if(typeof v=='number')o.push(v);});else o.push(T(ev(n)));}return o;};
const G=n=>n[0]==='g'?n[1]:th(V);
const vc=(a,l,h)=>{if(a.length<l||a.length>h)th(V);};
const F={
SUM:a=>f(nums(a).reduce((x,y)=>x+y,0)),
AVERAGE:a=>{const s=nums(a);return s.length?f(s.reduce((x,y)=>x+y,0)/s.length):th(D);},
MIN:a=>{const s=nums(a);return s.length?mn(...s):0;},
MAX:a=>{const s=nums(a);return s.length?mx(...s):0;},
COUNT:a=>{let n=0;for(const x of a){if(x[0]==='g')each(x[1],(c,r)=>{try{if(typeof get(c,r)==='number')n++;}catch{}});else try{const v=ev(x);if(typeof v=='number'||typeof v=='boolean')n++;else if(typeof v=='string'){T(v);n++;}}catch{}}return n;},
IF:a=>{vc(a,2,3);return H(ev(a[0]))?ev(a[1]):a[2]?ev(a[2]):false;},
VLOOKUP:a=>{vc(a,3,4);const v=ev(a[0]);if(v==null)th(A);const q=G(a[1]);const c=tr(T(ev(a[2])));const x=a[3]?H(ev(a[3])):true;if(c<1)th(V);if(c>q[2]-q[0]+1)th(R);const k=look(v,[q[0],q[1],q[0],q[3]],x?1:0);if(k<0)th(A);return get(q[0]+c-1,q[1]+k);},
INDEX:a=>{vc(a,2,3);const q=G(a[0]);let row=tr(T(ev(a[1]))),col;if(a[2])col=tr(T(ev(a[2])));else if(q[1]===q[3]&&q[2]>q[0]){col=row;row=1;}else col=1;if(row<1||col<1)th(V);if(row>q[3]-q[1]+1||col>q[2]-q[0]+1)th(R);return get(q[0]+col-1,q[1]+row-1);},
MATCH:a=>{vc(a,2,3);const v=ev(a[0]);if(v==null)th(A);const q=G(a[1]);let t=1;if(a[2])t=sg(tr(T(ev(a[2]))));if(q[1]!==q[3]&&q[0]!==q[2])th(A);const k=look(v,q,t);return k<0?th(A):k+1;},
CONCAT:a=>{let o='';for(const n of a){if(n[0]==='g')each(n[1],(c,r)=>{o+=S(get(c,r));});else o+=S(ev(n));}return o;},
LEFT:a=>side(a,1),
RIGHT:a=>side(a,0),
LEN:a=>{vc(a,1,1);return S(ev(a[0])).length;},
DATE:a=>{vc(a,3,3);const y=tr(T(ev(a[0]))),m=tr(T(ev(a[1]))),d=tr(T(ev(a[2])));if(y<1900||y>9999)th(U);const t=y*12+m-1,yy=fl(t/12);const s=Date.UTC(yy,t-yy*12,1)/864e5+d-1-EPOCH;if(s<61||s>2958465)th(U);return s;},
YEAR:a=>part(a,0),
MONTH:a=>part(a,1),
DAY:a=>part(a,2),
};
const side=(a,l)=>{vc(a,1,2);const t=S(ev(a[0]));let n=a[1]?tr(T(ev(a[1]))):1;if(n<0)th(V);return l?t.slice(0,n):n?t.slice(-n):'';};
const part=(a,k)=>{vc(a,1,1);const s=fl(T(ev(a[0])));if(s<61||s>2958465)th(U);const d=new Date((s+EPOCH)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];};
function ev(n){const[k,a,b,c]=n;
if(k==='l')return K(a)?th(a):a;
if(k==='g')return b?get(a[0],a[1]):th(V);
if(k==='n')return a==='+'?ev(b):-T(ev(b));
if(k==='p')return T(ev(a))/100;
if(k==='f')return Object.hasOwn(F,a)?F[a](b):th(M);
const x=ev(b);
if(a==='&')return S(x)+S(ev(c));
if('=<>'.includes(a[0]))return cmp(x,ev(c),a);
const l=T(x),r=T(ev(c));
return a==='+'?f(l+r):a==='-'?f(l-r):a==='*'?f(l*r):a==='/'?f(l/(r||th(D))):l===0?(r?r<0?th(D):0:th(U)):f(pw(l,r));}
const fmt=v=>K(v)?v.slice(1):typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?(v?'TRUE':'FALSE'):''+(v||0);
return order.map(ref=>{let v;try{v=get(at(ref)[0],at(ref)[1]);}catch(err){v=err;}return`${ref}\t${fmt(v)}\n`;}).join('');}
for(const id of readdirSync(I).sort()){mkdirSync(O+'/'+id,{recursive:true});writeFileSync(O+'/'+id+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')));}
