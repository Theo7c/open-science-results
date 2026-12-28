"""K2, K3, independent code: pure-Python integers, sparse boson dynamics on the
4-cycle p+ q+ q- p-.  Does not import words.py.  Trace on V_S(x)V_S computed from
rational-free one-spin traces by expanding each letter into its two tensor legs."""
import itertools, sys
EDGE={0:(0,1),1:(2,3),2:(0,2),3:(1,3)}   # vars p+=0,q+=1,p-=2,q-=3; X+,X-,Z+,-Z-
def act(l,vec):                          # y_i d_j + y_j d_i on {monomial:coef}
    i,j=EDGE[l]; out={}
    for m,c in vec.items():
        for a,b in((i,j),(j,i)):
            if m[b]:
                k=list(m); k[b]-=1; k[a]+=1; k=tuple(k); out[k]=out.get(k,0)+c*m[b]
    return out
def monos(n): return [m for m in itertools.product(range(n+1),repeat=4) if sum(m)==n] if n>=0 else []
def diag(w,m):
    v={m:1}
    for l in reversed(w):
        v=act(l,v)
        if not v: return 0
    return v.get(m,0)
def one(n):                              # f(word in x,z) = Tr on V_{n/2} of 2S^x,2S^z
    cache={}
    def f(w):
        if w in cache: return cache[w]
        tot=0
        for k0 in range(n+1):
            v={k0:1}
            for a in reversed(w):
                o={}
                for k,c in v.items():
                    if a=='z': o[k]=o.get(k,0)+c*(2*k-n)
                    else:
                        if k<n:o[k+1]=o.get(k+1,0)+c*(n-k)
                        if k>0:o[k-1]=o.get(k-1,0)+c*k
                v=o
            tot+=v.get(k0,0)
        cache[w]=tot; return tot
    return f
AX="xxzz"
def direct(w,f):
    tot=0
    for legs in itertools.product((0,1),repeat=len(w)):
        s=1; p=["",""]
        for l,g in zip(w,legs):
            p[g]+=AX[l]
            if (l==1 and g==1) or (l==3 and g==0): s=-s
        tot+=s*f(p[0])*f(p[1])
    return tot
Lmax=int(sys.argv[1])
# In the monomial action a 4x4 letter is 2*(spin-1/2 doubled op)/... : check scale
for n in (1,2,3,4):
    f=one(n); Lm=min(Lmax,Lmax if n<4 else Lmax-1); cnt=bad2=bad3=neg=0
    A=monos(n); B=monos(n-2)
    for L in range(1,Lm+1):
        for w in itertools.product(range(4),repeat=L):
            if w!=min(w[i:]+w[:i] for i in range(L)): continue   # cyclic classes
            DA={m:diag(w,m) for m in A}; tb=0
            for m in B:
                b=diag(w,m); tb+=b
                for z in range(4):
                    k=list(m); k[z]+=2
                    if DA[tuple(k)]<b: bad3+=1
            t=sum(DA.values())-tb
            cnt+=1; neg+=t<0
            if direct(w,f)!=2**L*t: bad2+=1      # letters are 2*S; monomial action is S_+-
    print(f"S={n}/2 L<={Lm} cyclic classes={cnt} K2 mismatches={bad2} K3 violations={bad3} negative={neg}",flush=True)
