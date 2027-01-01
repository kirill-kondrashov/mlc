"""Finite samples of Section 14. Requires python-flint 0.9.0.

Run from the root with python3 scripts/side_window.py --jobs 8.
See docs/experiments/side_window.md for the analytic certificate.
"""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from flint import acb, arb, ctx


def words(chain):
    """Substitute the two binary words for each successive 1/d wake."""
    a, b = '0', '1'
    for d in chain:
        if d < 2:
            raise ValueError(chain)
        a, b = a * (d-1) + b, a * (d-2) + b + a
    return a, b


def orbit(c, n):
    z, derivative = c, acb(1)
    for _ in range(1, n):
        derivative = 2*z*derivative + 1
        z = z*z + c
    return z, derivative


def step(c, n, target, radius):
    # Midpoints are only proposals. All acceptance tests use ball arithmetic.
    for _ in range(12):
        z, derivative = orbit(c, n)
        if abs(z-target) < 1 and abs(derivative) > 0:
            return c, derivative
        if not abs(derivative) > 0:
            break
        c = (c - (z-target)/derivative).mid()
        if not c.is_finite():
            break
    raise ArithmeticError((n, target, radius))


def trace(word, last, bits):
    yield from trace_angle(int(word, 2), (1 << len(word)) - 1, len(word), last, bits)


def trace_angle(numerator, denominator, first, last, bits, *, parameters=False):
    """As in trace(), allowing an arbitrary rational angle in turns."""
    ctx.prec = bits
    unit = lambda u: acb(arb(2*u)/denominator).exp_pi_i()
    exp16 = arb(16).exp()
    c = (exp16*unit(numerator)).mid()
    if not abs(c-exp16*unit(numerator)) < 1:
        raise ArithmeticError("initial point")
    d = acb(1)
    radius = 3*exp16/10
    levels = [(arb(64-i)/2, (arb(64-i)/2).exp()) for i in range(1, 33)]
    for n in range(2, last+6):
        numerator = 2*numerator % denominator
        phase = unit(numerator)
        for s, modulus in levels:
            old = c
            c, d = step(c, n, modulus*phase, radius)
            if not abs(c-old) < radius:
                raise ArithmeticError(("branch", n, s, abs(c-old), radius))
            scale = min(s/16, arb(3)*(1 << (n-1))/10)
            radius = scale*modulus/abs(d)
        k = n-5
        if k >= first:
            value = arb(k*k)/abs(d)
            if not value.rad() < value.mid()/10**12:
                raise ArithmeticError(("accuracy", k))
            yield (k, value, c) if parameters else (k, value)


def run(task):
    chain, side, multiple, start = task
    word = words(chain)[side]
    q = len(word)
    end = q + ((q**6-1).bit_length()) - 1
    last = max(end, multiple*q)
    bits = start
    while True:
        try:
            samples = list(trace(word, last, bits))
            break
        except ArithmeticError:
            if bits >= 2048:
                raise
            bits *= 2
    rows = []
    for k, v in samples:
        # Decimal values are rounded outwards with slack for printing.
        lower = (v * arb('0.99998')).lower().str(15, radius=False)
        upper = (v * arb('1.00002')).upper().str(15, radius=False)
        if not (arb(lower) < v * arb('0.99999') and arb(upper) > v * arb('1.00001')):
            raise ArithmeticError("decimal enclosure")
        rows.append(('-'.join(map(str, chain)), side, q, k, int(k <= end), lower, upper))
    return rows


def cases():
    for d in (2, 3, 4, 5, 8, 12, 16, 24, 32, 48, 64, 96, 128):
        yield (d,)
    for d, depth in [(2, 7), (3, 4), (4, 3), (5, 3)]:
        for i in range(2, depth+1):
            yield (d,)*i
    for ds in [(2,3), (2,3,4), (2,3,4,5), (3,9), (2,4), (2,4,16), (4,16)]:
        yield ds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--bits', type=int, default=128)
    parser.add_argument('--multiple', type=int, default=4)
    parser.add_argument('--out', type=Path, default=Path('docs/experiments/side_window.csv'))
    args = parser.parse_args()
    tasks = [(ds, side, args.multiple, args.bits) for ds in cases() for side in range(2)]
    with ProcessPoolExecutor(args.jobs) as pool:
        results = list(pool.map(run, tasks))
    with args.out.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['chain', 'side', 'q', 'k', 'window', 'k2a_lower', 'k2a_upper'])
        for rows in results:
            writer.writerows(rows)


if __name__ == '__main__':
    main()
