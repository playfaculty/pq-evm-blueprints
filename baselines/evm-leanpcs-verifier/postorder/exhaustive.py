"""Compare the sibling positions and register/stack control flow, independently of a concrete hash."""
from random import Random
from collections import Counter

def children_root(lhs, rhs):
    lh,li=lhs; rh,ri=rhs
    assert lh==rh and li%2==0 and ri==li+1
    return (lh+1,li//2)

def level_nodes(depth, queries):
    cur=queries[:]; result=[]
    for h in range(depth):
        curset=set(cur)
        result.extend((h,i^1) for i in cur if (i^1) not in curset)
        cur=sorted({i//2 for i in cur})
    return result

def dfs_nodes(depth,queries):
    result=[]
    def visit(h,i,qs):
        if not h:return
        split=(2*i+1)<<(h-1)
        cut=next((p for p,q in enumerate(qs) if q>=split),len(qs))
        if cut:visit(h-1,2*i,qs[:cut])
        if cut<len(qs):visit(h-1,2*i+1,qs[cut:])
        if not cut:result.append((h-1,2*i))
        if cut==len(qs):result.append((h-1,2*i+1))
    visit(depth,0,queries)
    return result

def stack(depth,queries,siblings):
    if not queries or queries[-1]>=2**depth or any(a>=b for a,b in zip(queries,queries[1:])):return False
    st=[];off=0
    for k,i in enumerate(queries):
        h=0;digest=(0,i)
        stop=depth if k+1==len(queries) else (i^queries[k+1]).bit_length()-1
        while True:
            cap=min(stop,st[-1][0] if st else depth)
            while h<cap:
                if off==len(siblings):return False
                helper=siblings[off]; off+=1
                digest=children_root(helper,digest) if i%2 else children_root(digest,helper)
                i//=2;h+=1
            if h==stop:break
            height,left=st.pop()
            assert h==height
            digest=children_root(left,digest);h+=1;i//=2
        if stop<depth:st.append((stop,digest))
        else: assert not st and i==0 and digest==(depth,0)
    return off==len(siblings)

def check(d,q):
    l=level_nodes(d,q);f=dfs_nodes(d,q)
    assert len(set(f))==len(l) and sorted(l)==sorted(f)
    assert stack(d,q,f)
    if f: assert not stack(d,q,f[:-1])
    assert not stack(d,q,f+[(0,0)])
    return len(f)

counts=Counter()
for d in range(5):
    n=1<<d
    for flags in range(1,1<<n):
        q=[i for i in range(n) if flags>>i&1]
        counts['exhaustive']+=1;counts['helpers']+=check(d,q)
rng=Random(4226)
for _ in range(1600):
    d=rng.randrange(5,21);n=1<<d
    q=sorted(rng.sample(range(n),rng.randrange(1,min(n,80)+1)))
    counts['random']+=1;counts['helpers']+=check(d,q)
for d,q in ((0,[]),(1,[0,0]),(6,[4,2]),(4,[15,16]),(8,[256])):
    assert not stack(d,q,[])
print(dict(counts), 'five guard boundaries')
