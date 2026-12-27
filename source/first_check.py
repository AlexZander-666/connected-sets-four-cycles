"""Independent definition tests and rooted-polynomial checks for task 42. Stdlib only."""
from itertools import combinations_with_replacement, product
from collections import Counter


def edges(path):
    return {tuple(sorted(e)) for e in zip(path,path[1:])}


def adj(n,E):
    g=[set() for i in range(n)]
    for i,j in E:
        assert 0<=i<j<n
        g[i].add(j);g[j].add(i)
    return g


def cycles(g):
    # The minimum vertex starts. The first vertex after it is smaller than the last.
    out=[]
    def visit(s,seq):
        for w in sorted(g[seq[-1]]):
            if w==s and len(seq)>=3 and seq[1]<seq[-1]:out.append(tuple(seq))
            elif w>s and w not in seq:visit(s,seq+[w])
    for s in range(len(g)):visit(s,[s])
    return out


def connected(g,mask):
    if not mask:return False
    seen=mask&-mask
    work=seen
    while work:
        b=work&-work
        work^=b
        for v in g[b.bit_length()-1]:
            if mask>>v&1 and not seen>>v&1:
                seen|=1<<v;work|=1<<v
    return seen==mask


def direct(n,E,r):
    g=adj(n,E)
    assert connected(g,(1<<n)-1)
    H=S=0
    for mask in range(1,1<<n):
        if connected(g,mask):
            if mask>>r&1:H+=1
            else:S+=1
    return H,S


def theta(lengths):
    a,b,c=lengths
    assert min(lengths)>=1 and lengths.count(1)<=1
    paths=[];E=set();m=2
    for d in lengths:
        p=[0]+list(range(m,m+d-1))+[1]
        m+=d-1
        assert not E&edges(p)
        E|=edges(p);paths.append(p)
    return m,E,paths


def mon(seq,z):
    t=1
    for v in seq:t*=z[v]
    return t


def poly(paths,z):
    # Endpoints absent, only one, both: use maximal terminal runs and one full arm.
    ans=0
    ints=[p[1:-1] for p in paths]
    for u in ints:
        ans+=sum(mon(u[i:j],z) for i in range(len(u)) for j in range(i+1,len(u)+1))
    for e in (0,1):
        t=z[e]
        for u in ints:
            if e:u=u[::-1]
            t*=sum(mon(u[:i],z) for i in range(len(u)+1))
        ans+=t
    allp=none=1
    for u in ints:
        k=len(u)
        gap=sum(mon(u[:i]+u[j:],z) for i in range(k) for j in range(i+1,k+1))
        allp*=gap+mon(u,z);none*=gap
    return ans+z[0]*z[1]*(allp-none)


def arms_test():
    # Check the boundary m=4,5, both sides m=6,7, and the first three-arm long shape.
    roots=0;equal=[];seen=set()
    for lengths in combinations_with_replacement(range(1,8),3):
        if lengths[1]==1 or sum(lengths)>10:continue
        m,E,P=theta(lengths);g=adj(m,E)
        assert len(cycles(g))==3 and len(E)-m+1==2
        for r in range(m):
            h,s=direct(m,E,r);roots+=1
            if r<2:tag='end'
            else:
                j=next(i for i,u in enumerate(P) if r in u)
                pos=P[j].index(r)
                tag=(j,pos,lengths[j]-pos)
            seen.add((lengths,tag))
            z=[1]*m;total=poly(P,z);z[r]=0
            assert (h,s)==(total-poly(P,z),poly(P,z))
            deficit=2**(m-1)-h
            assert deficit>=2**(m-1-len(g[r]))-1
            for q in (4,7,8):
                gain=q*deficit+(m+2)-s
                iseq=r<2 and (lengths==(1,2,2) or (q==4 and lengths==(2,2,2)))
                assert gain>=0 and (gain==0)==iseq,(r,lengths,q,h,s,gain)
                if gain==0 and r==0:equal.append((lengths,q,h,s))
    print('theta m=4..9; actual roots',roots,'parameter tags up to endpoint symmetry',len(seen))
    print('zero gain, one representative for two ends',equal)


def guard(A,B,r,E):
    return A&B=={r} and not any((i in A-B and j in B-A) or (j in A-B and i in B-A) for i,j in E)


def controls():
    A={0,1};B={0,2};E={(0,1),(0,2)}
    assert guard(A,B,0,E) and direct(3,E,0)==(4,2)
    E.add((1,2))
    assert not guard(A,B,0,E) and direct(3,E,0)==(4,3)
    print('P3 h=4 s=2 N=6; extra cross-edge h=4 s=3 N=7, old formula rejected')
    m,E,P=theta((1,2,2))
    assert not guard(set(P[1]),set(P[2]),0,E)
    assert (len(E)-m+1,len(cycles(adj(m,E))))==(2,3)
    print('diamond rank=2 actual=3; double common endpoint rejected; cycles',cycles(adj(m,E)))
    # Removing the weight 4 turns the m=5 tie into a loss.
    m,E,P=theta((2,2,2));h,s=direct(m,E,0)
    delta=lambda q:q*((1<<(m-1))-h)+m+2-s
    assert (h,s,delta(1),delta(4),delta(8))==(15,11,-3,0,4)
    print('K2,3 end h=15 s=11; gain q=1,4,8',delta(1),delta(4),delta(8))


def tree_profile(v,children):
    h=1;s=0
    for w in children.get(v,[]):
        a,b=tree_profile(w,children)
        h*=1+a;s+=a+b
    return h,s


def decorated(lengths,r,ell,d,parents):
    m,E,P=theta(lengths); cur=r;n=m;chain=[r]
    for i in range(d):
        E.add((cur,n));cur=n;chain.append(n);n+=1
    cycle=[cur]+list(range(n,n+ell-1));n+=ell-1
    E|=edges(cycle+[cur])
    base=n;children={}
    for j in parents:
        assert 0<=j<n
        E.add((j,n));children.setdefault(j,[]).append(n);n+=1
    z,s=zip(*(tree_profile(v,children) for v in range(base)))
    # Rooted weighted cycle: full set + all nonempty proper cyclic intervals.
    def cyc(w):
        return mon(cycle,w)+sum(mon((cycle*2)[j:j+k],w)
            for j in range(ell) for k in range(1,ell))
    z=list(z);extra=sum(s)
    allc=cyc(z);t=z[cur];z[cur]=0;S=cyc(z)+extra;H=allc-cyc(z);z[cur]=t
    for u in reversed(chain[:-1]):H,S=z[u]*(1+H),S+H
    z[r]=H;total=poly(P,z);z[r]=0;avoid=poly(P,z)
    assert len(cycles(adj(n,E)))==4
    pair=direct(n,E,r)
    assert pair==(total-avoid,avoid+S)
    print('decorated',lengths,'root',r,'cycle',ell,'bridges',d,'parents',parents,
          'n',n,'h,s',pair,'N',sum(pair),'cycles 4')


def main():
    controls()
    arms_test()
    decorated((1,2,2),0,3,0,[])
    decorated((2,2,2),0,3,0,[])
    decorated((1,2,2),0,3,0,[0])
    decorated((1,2,3),4,4,0,[0,4,5,8])
    decorated((1,2,2),2,3,2,[0,2,4,5,7,8])
    decorated((2,2,2),1,3,1,[0,1,5,6,8])
    print('PASS')

if __name__=='__main__':main()
