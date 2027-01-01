"""Report sensitivity and log-log fits. No extrapolation to the boundary."""
import csv
from pathlib import Path
import numpy as np


def main():
    with (Path(__file__).resolve().parents[1]/'docs/experiments/impression_cost.csv').open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows)==288
    for k in (4,8,12,16):
        block = [r for r in rows if int(r['k'])==k]
        fine = [r for r in block if r['mesh']=='fine']
        q = np.array([float(r['q']) for r in fine])
        assert np.array_equal(q,np.tile([8,16,24,32,48,64],6))
        y = np.array([float(r['cost50']) for r in fine])
        coarse = np.array([float(r['cost50']) for r in block if r['mesh']=='coarse'])
        assert np.all(np.isfinite(y)) and np.all(y>=2*np.log(2))
        train = q<=32
        beta,logc = np.polyfit(np.log(q[train]),np.log(y[train]),1)
        pred = np.exp(logc)*q[~train]**beta
        slopes = np.polyfit(np.log(q[:6]),np.log(y.reshape(6,6).T),1)[0]
        print(k,'median',np.median(y),'mesh',max(abs(y-coarse)),
              'C',np.exp(logc),'beta',beta,'holdout max factor',
              np.exp(max(abs(np.log(pred/y[~train])))),'individual',slopes)
        if k==16:
            for i in range(0,len(y),6):
                print(fine[i]['centre'],y[i:i+6],fine[i]['product50'],fine[i+5]['product50'])
    with (Path(__file__).resolve().parents[1]/'docs/experiments/impression_cost_deep.csv').open() as f:
        deep = list(csv.DictReader(f))
    assert len(deep)==48
    q = np.array([float(r['q']) for r in deep[1::2]])
    v = np.array([float(r['cost50']) for r in deep])
    assert np.all(np.isfinite(v))
    beta,logc = np.polyfit(np.log(q),np.log(v[1::2]),1)
    print(24,'C',np.exp(logc),'beta',beta,'mesh',max(abs(v[::2]-v[1::2])))
    rows.extend(deep)
    print('step difference',max(float(r['check']) for r in rows))


if __name__=='__main__':
    main()
