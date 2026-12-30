"""Deeper checks of the predicted limiting cancellation for the period-two ray."""
import csv
from side_returns import statistics
from side_moments import DATA
from side_window import trace_angle


def samples():
    for k,_,c in trace_angle(1,3,32,128,512,parameters=True):
        if k in (32,64,96,128):
            yield k,*statistics(c,k+5,2)[:2]


if __name__ == '__main__':
    with (DATA/'side_longreturn.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow(['k','H2lo','H2hi'])
        writer.writerows(samples())
