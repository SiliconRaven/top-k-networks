"""Generate a top-four selection network. Each gate sends the smaller value first."""
from argparse import ArgumentParser
from itertools import combinations


def network(n):
    if n < 6:
        raise ValueError('n must be at least six')
    gates = []

    def state(start, size):
        if size == 5:
            a,b,c,d,e = range(start, start+5)
            gates.append((d,e))
        elif size == 6:
            x,a,b,c,d,e = range(start, start+6)
            gates.extend([(d,e),(x,a),(x,b),(x,d)])
        elif size < 10:
            a,b,c,d,e = state(start, size-2)
            f,g = start+size-2,start+size-1
            gates.extend([(f,g),(a,c),(a,e),(a,f),(b,d),(b,f)])
            return c,d,e,f,g
        else:
            k = size//2
            a,b,c,d,e = state(start,k)
            f,g,h,i,j = state(start+k,size-k)
            gates.extend([
                (f,d),(j,a),(c,h),(e,b),
                (a,d),(f,c),(j,h),(b,i),
                (e,j),(g,a),(b,c),
                (a,j),(g,c),
                (a,c)])
            return d,i,j,c,h
        return a,b,c,d,e

    a,b,c,d,e = state(0,n)
    gates.extend([(a,b),(a,e),(a,c),(a,d)])
    # Rewire according to the evolution of strictly increasing test data.
    labels = list(range(n))
    normal = []
    for i,j in gates:
        if labels[i]>labels[j]:
            labels[i],labels[j] = labels[j],labels[i]
        normal.append((labels[i],labels[j]))
    assert {labels[k] for k in (b,c,d,e)} == set(range(n-4,n))
    assert len(normal) == 3*n-10
    return normal


def depth(n,gates):
    level = [0]*n
    for i,j in gates:
        level[i] = level[j] = 1+max(level[i],level[j])
    return max(level)


def verify(n,gates):
    """Every weight-four Boolean input must put its ones in the last four wires."""
    for high in combinations(range(n),4):
        v = [False]*n
        for i in high:
            v[i] = True
        for i,j in gates:
            if v[i] and not v[j]:
                v[i],v[j] = False,True
        if not all(v[-4:]):
            raise ValueError(f'bad input {high}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('--verify',action='store_true')
    args = parser.parse_args()
    gates = network(args.n)
    if args.verify:
        verify(args.n,gates)
    print('size',len(gates),'depth',depth(args.n,gates))
    print(gates)
