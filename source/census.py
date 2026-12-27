"""All isomorphism types with <= 4 cycles through order 9, grown from one vertex.

No block assumptions and no use of the claimed maximum in generation. An induced
connected subgraph cannot gain cycles. A spanning-tree leaf can be removed while
retaining connectedness. Each new cycle through the new vertex consists of one
old simple path with two distinct attachment endpoints.
"""
from itertools import combinations,permutations
from collections import Counter,defaultdict
import sys


def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b


def old_paths(g):
    n=len(g);cnt=[[0]*n for _ in range(n)]
    def walk(i,j,seen):
        for k in bits(g[j]&~seen):
            if k>i:cnt[i][k]+=1
            walk(i,k,seen|1<<k)
    for i in range(n):walk(i,i,1<<i)
    return cnt


def partition(g):
    block=defaultdict(list)
    for i,r in enumerate(g):block[r.bit_count()].append(i)
    part=[block[k] for k in sorted(block)]
    while True:
        cell=[sum(1<<i for i in c) for c in part]
        new=[]
        for c in part:
            if len(c)==1:
                new.append(c);continue
            keys=defaultdict(list)
            for i in c:keys[tuple((s&g[i]).bit_count() for s in cell)].append(i)
            new.extend(keys[k] for k in sorted(keys))
        if len(part)==len(new):return cell
        part=new


def canon(g):
    # Every relabelling respecting the canonical color classes. Within a class,
    # interchangeable twins may be ordered arbitrarily. Rows are loop-free.
    parts=partition(g)
    order=[]
    def rec(k):
        if k==len(parts):
            return tuple(sum(1<<j for j,w in enumerate(order) if g[v]>>w&1) for v in order)
        cell=tuple(bits(parts[k]))
        twins=all(((g[v]^g[w])&~((1<<v)|(1<<w)))==0 for v,w in combinations(cell,2))
        best=None
        for chunk in ([cell] if twins else permutations(cell)):
            order.extend(chunk)
            x=rec(k+1)
            del order[-len(chunk):]
            if best is None or x<best:best=x
        return best
    return rec(0)


def extend(graphs):
    new={};attempts=0
    for g,num in graphs.items():
        n=len(g);paths=old_paths(g)
        for k in range(1,min(3,n)+1):
            # k>=4 creates at least C(4,2)=6 cycles by old connectedness.
            if num+k*(k-1)//2>4:break
            for nbr in combinations(range(n),k):
                cy=num+sum(paths[i][j] for i,j in combinations(nbr,2))
                if cy>4:continue
                attempts+=1
                mask=sum(1<<i for i in nbr)
                aug=tuple(row|(((mask>>i)&1)<<n) for i,row in enumerate(g))+(mask,)
                code=canon(aug)
                assert new.setdefault(code,cy)==cy
    return new,attempts


def number(g):
    # A nonempty set is connected iff it is a singleton or deleting some one
    # member keeps it connected and that member had a neighbor in the set.
    ok=bytearray(1<<len(g))
    for s in range(1,len(ok)):
        for i in bits(s):
            t=s^(1<<i)
            if not t or (ok[t] and g[i]&t):
                ok[s]=1;break
    return sum(ok)


def edges(g):
    return tuple((i,j) for i,r in enumerate(g) for j in bits(r) if i<j)


def designed(n,kind):
    e=[]
    if kind=='diamond':
        e=[(0,j) for j in range(1,n)]+[(1,2),(2,3),(4,5)]
    if kind=='bipartite':
        assert n==7
        e=[(i,j) for i in range(2) for j in (2,3,4)]+[(0,5),(5,6),(6,0)]
    if kind=='cactus':
        e=[(0,j) for j in range(1,n)]+[(1,2),(3,4),(5,6),(7,8)]
    a=[0]*n
    for i,j in e:
        a[i]|=1<<j;a[j]|=1<<i
    return canon(tuple(a))


def main():
    g={(0,):0};attempts=0
    for n in range(1,10):
        if n>=2:g,attempts=extend(g)
        histogram=Counter(g.values())
        legal=[(number(h),h) for h,c in g.items() if c==4]
        best=max((v for v,h in legal),default=None)
        winners={h for v,h in legal if v==best}
        print('n',n,'augmentations',attempts,'isotypes(d=0..4)',[histogram[k] for k in range(5)],
              'max',best,'classes',len(winners),flush=True)
        expected={}
        if n>=6:expected[designed(n,'diamond')]='diamond'
        if n==7:expected[designed(n,'bipartite')]='bipartite'
        if n>=9:expected[designed(n,'cactus')]='cactus'
        assert winners==set(expected), (n,winners,expected)
        assert (best==2**(n-1)+n+3 if n>=6 else best is None)
        for h in sorted(winners):
            print(' ',expected[h],edges(h))
        if len(legal)>1:print('  values',sorted(Counter(v for v,h in legal).items(),reverse=True)[:4])
    print('PASS')
if __name__=='__main__':main()
