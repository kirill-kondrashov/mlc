"""Extend a selection of Section 14 periodic rays to four or more dyadic blocks."""
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from side_window import run

OUT = Path(__file__).resolve().parents[1]/'docs/experiments/side_blocks.csv'
CHAINS = [(4,), (8,), (16,), (24,), (32,), (2,2), (2,2,2), (2,2,2,2),
          (2,2,2,2,2), (2,4), (2,3,4), (3,9), (4,8), (2,4,4)]


if __name__ == '__main__':
    with ProcessPoolExecutor(16) as pool, OUT.open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['chain','side','q','k','window','k2a_lower','k2a_upper'])
        for rows in pool.map(run,[(ds,side,16,256) for ds in CHAINS for side in range(2)]):
            writer.writerows(rows)
            print(rows[0][:3],flush=True)
