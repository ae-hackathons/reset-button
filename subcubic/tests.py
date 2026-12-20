"""Independent, finite checks of the examples and the pair-count reduction.
Run python3 tests.py. The formal proof does not rely on these tests.
"""
from collections import deque
from itertools import combinations, product
from math import comb

def push(mask, a):
    out = 0
    while mask:
        i = (mask & -mask).bit_length()-1
        out |= 1 << a[i]
        mask ^= 1 << i
    return out

def reach(n, letters, start=None):
    if start is None: start = (1 << n)-1
    dist = {start:0}
    todo = deque([start])
    while todo:
        s = todo.popleft()
        for a in letters:
            y = push(s,a)
            if y not in dist:
                todo.append(y)
                dist[y] = 1+dist[s]
    return dist

def rt(dist):
    return min(d for s,d in dist.items() if s.bit_count()==1)

def actions(m, mode):
    patterns = list(product(range(2),repeat=m))
    if mode=='global': patterns=[(0,)*m,(1,)*m]
    if mode=='rare': patterns=[x for x in patterns if sum(x)<=2]
    sites = list(range(m))
    moves = [sites,[0]+[0]+sites[2:]]
    for i in range(m-1):
        a=sites.copy()
        a[i],a[i+1]=a[i+1],a[i]
        moves.append(a)
    return sorted(set(tuple(2*f[j//2]+b[f[j//2]] for j in range(2*m))
                      for f,b in product(moves,patterns)))

def check_modes():
    for m in range(3,7):
        for mode in ['global','free','rare']:
            alpha=actions(m,mode)
            d=reach(2*m,alpha)
            assert all(1<<i in d for i in range(2*m))
            assert rt(d)==comb(m,2)
            assert all(t==0 or comb(m-s.bit_count()+1,2)<=t for s,t in d.items())
            for k in range(1,m):
                assert min(t for s,t in d.items() if s.bit_count()==m-k)==comb(k+1,2)
            seed=sum(1<<(2*i) for i in range(m))
            images=reach(2*m,alpha,seed)
            full=[s for s in images if s.bit_count()==m]
            expected={'global':2,'free':2**m,'rare':1+m+comb(m,2)}[mode]
            assert len(full)==expected
            hits=[sum((s>>x)&(s>>y)&1 for s in full)
                  for x,y in combinations(range(2*m),2) if x//2!=y//2]
            if mode=='free': assert min(hits)*4==len(full)
            if mode=='rare':
                pairs=[(i,j) for i,j in combinations(range(1,2*m,2),2)]
                assert all(any((s>>x)&(s>>y)&1 for s in full) for x,y in pairs)
                assert max(sum((s>>x)&(s>>y)&1 for x,y in pairs) for s in images)==1
            print(f'{m:2} {mode:6}  n={2*m:2}  letters={len(alpha):3}  reset={rt(d):2}  full-site images={len(full):2}')

def search():
    n=4
    maps=list(product(range(n),repeat=n))
    stats=[0,0,0,0]
    for a,b in combinations(maps,2):
        letters=(a,b)
        d=reach(n,letters)
        if not all(1<<i in d for i in range(n)):continue
        stats[0]+=1
        T=rt(d)
        stats[3]=max(stats[3],T)
        # mu is the minimum distance of a pair to any singleton.
        mu={(i,j):rt(reach(n,letters,(1<<i)|(1<<j))) for i,j in combinations(range(n),2)}
        for R in d:
            if R.bit_count()<2: continue
            stats[1]+=1
            images=reach(n,letters,R)
            for t in range(1,max(mu.values())+1):
                def deg(S,t):
                    return max(sum(1 for (i,j),u in mu.items() if u<=t and
                        (S>>i)&(S>>j)&1 and x in (i,j)) for x in range(n))
                if all(c>t or s.bit_count()>=2 for s,c in images.items()):
                    # The longest pair distance in R need not be the reset time.
                    if any(u>=t and (R>>i)&(R>>j)&1 for (i,j),u in mu.items()):
                        seen=sum(1 for (i,j),u in mu.items() if u<=t and
                            any((s>>i)&(s>>j)&1 for s in images))
                        assert seen>=t
                orig=deg(R,t)
                for S,cost in images.items():
                    if cost<=t:
                        assert deg(S,t-cost)<=orig
                        stats[2]+=1
    assert stats[3]==9
    print('Four states, unordered distinct letter pairs, labelled states')
    print('strongly connected synchronizing machines, images, degree checks, max reset:',stats)

if __name__=='__main__':
    check_modes()
    search()
