"""Outward enclosures of finite dyadic block statistics on periodic sides."""
import csv
from collections import defaultdict
from pathlib import Path
from flint import arb, ctx

DATA = Path(__file__).resolve().parents[1]/'docs/experiments'


def load(stem):
    result = defaultdict(dict)
    with (DATA/(stem+'.csv')).open() as f:
        for r in csv.DictReader(f):
            key = r['chain'],int(r['side']),int(r['q'])
            k = int(r['k'])
            assert k not in result[key]
            lo,hi = [arb(r['k2a_'+s])/(k*k) for s in ('lower','upper')]
            assert 0 < lo and lo < hi
            result[key][k] = (lo,hi)
    return result


def phi(x):
    return x*(1+1/x).log()


def stats(a,q,count):
    blocks = [sum(a[k] for k in range(q<<m,q<<(m+1))) for m in range(count)]
    return [*blocks,max(blocks),sum(blocks),sum(map(phi,blocks)),
            sum(phi(a[k]) for k in range(q,q<<count)),
            sum(x.sqrt() for x in blocks),sum(x.sqrt()*x.sqrt().sqrt() for x in blocks),
            sum(a[k].sqrt() for k in range(q,q<<count)),
            sum(x*(1+(1+1/x).log()).log() for x in blocks)]


def outward(x,side):
    v = x*(1+arb('1e-10')*(2*side-1))
    s = v.mid().str(15,radius=False)
    assert (arb(s)<x if side==0 else x<arb(s))
    return s


def main():
    ctx.prec = 160
    data = load('side_window')
    deep = load('side_blocks')
    for key,rows in deep.items():
        if key in data:
            for k,(lo,hi) in rows.items():
                if k in data[key]:
                    l,h = data[key][k]
                    assert lo<h and l<hi
    with (DATA/'side_moments.csv').open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['chain','side','q','blocks','bound','M0','M1','M2','M3',
                         'peak','mass','block_log','term_log','p50','p75','term_p50','block_loglog'])
        for source,count in [(data,2),(deep,4)]:
            for (name,side,q),rows in source.items():
                assert (name,1-side,q) in source
                for i,label in enumerate(('lower','upper')):
                    a={k:t[i] for k,t in rows.items()}
                    vals=[outward(x,i) for x in stats(a,q,count)]
                    writer.writerow([name,side,q,count,label,*vals[:count],
                                     *(['']*(4-count)),*vals[count:]])


if __name__=='__main__':
    main()
