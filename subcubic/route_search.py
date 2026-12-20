"""Search for two reachable sets requiring incompatible routes to one target pair."""
from tests import reach, push, rt, combinations, product
from random import Random

def find(n,a):
    Q=(1<<n)-1
    start=reach(n,a)
    if not all(1<<i in start for i in range(n)):return
    d={s:reach(n,a,s) for s in start if s.bit_count()>=2}
    cost={s:min(t for y,t in dd.items() if y.bit_count()<s.bit_count()) for s,dd in d.items()}
    toll={s:min((t-1)//(s.bit_count()-y.bit_count()) for y,t in dd.items() if y.bit_count()<s.bit_count()) for s,dd in d.items()}
    for X,Y in combinations(d,2):
        T=min(toll[X],toll[Y])
        if T<2 or X.bit_count()==Y.bit_count():continue
        for i,j in combinations(range(n),2):
            pair=(1<<i)|(1<<j)
            m=rt(reach(n,a,pair))
            if m>=T or X&pair==pair or Y&pair==pair:continue
            def target(x,s):
                return x.bit_count()==s.bit_count() and x&pair==pair and cost[x]==m
            if not all(any(target(y,s) for y in d[s]) for s in (X,Y)):continue
            vis={(X,Y)}
            todo=[(X,Y)]
            for x,y in todo:
                if target(x,X) and target(y,Y):break
                for f in a:
                    z=push(x,f),push(y,f)
                    if z[0].bit_count()!=X.bit_count() or z[1].bit_count()!=Y.bit_count() or z in vis:continue
                    todo.append(z)
                    vis.add(z)
            else:
                return X,Y,T,i,j,m,len(vis)
if __name__=='__main__':
    rng=Random(9173)
    for n in range(4,10):
        for step in range(4000):
            a=tuple(tuple(rng.choices(range(n),k=n)) for _ in range(2))
            res=find(n,a)
            if res:
                print(n,step,a,res)
                raise SystemExit
