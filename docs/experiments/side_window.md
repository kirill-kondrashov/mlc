# Finite ray samples for Section 14

Run from the repository root in an environment with Python and python-flint 0.9.0.

```sh
python3 -m pip install python-flint==0.9.0
python3 scripts/side_window.py --jobs 8
python3 -m pytest -q scripts/test_side_window.py
```

The two inputs for each chain are purely periodic binary angles. Start with
the words 0 and 1. For a denominator d replace the current pair A,B by
A^(d−1)B and A^(d−2)BA, where powers denote concatenation. A final word
of length q and integer value m represents y = 2πm/(2^q−1).
For a single d these are the two angles in necklace.wake_angles.
The chains model repeated and mixed satellite tuning. No identification
with the full set of sides of any test domain is assumed.

Each row encloses k²/|F'_{k+5}(Z(2^{-k}+iy))|. The flag window selects
q ≤ k < q + ceil(6 log₂ q), computed by integer bit length. The remaining
rows extend the sample through 4q. The maximum in either finite sample
is a lower bound for the infinite supremum over those two angles. An upper
bound for the finite maximum cannot certify the infinite tail.

## Checking the branch and the error

All acceptance comparisons use Arb or Acb balls. A midpoint Newton
iteration proposes a point c, which is treated as an exact dyadic complex
number for the subsequent interval evaluation. Results are conditional
on the arithmetic implementation and the following analytic argument.
This is separate from the Lean audit.

Write D = 2^(n−1), w = t + iy, s = Dt. We begin at n = 1, t = 16,
then double D and decrease s from 32 to 16 by steps of 1/2 each time.
At each accepted point |F_n(c) − exp(Dw)| < 1 and |F'_n(c)| > 0.

**Exterior error.** On |F_n(c)| > 4 we have |c| ≤ |F_n(c)|, since
for |c| > 4 the moduli increase from the first iterate. Put u = F_n(c).
The successive iterates u_j starting at u satisfy |u_j| ≥ |u|.
The product formula in Section 14 gives

    Φ(c)^D = u exp(∑_{j≥0} 2^(−j−1) log(1+c/u_j²)).

Indeed, the right side is holomorphic there by normal convergence.
Its log modulus equals Dg(c) by telescoping. The domain is connected
since no component of a polynomial superlevel set can be bounded by
the maximum principle, and the exterior of a large disc belongs to it.
The ratio to Φ(c)^D is constant and tends to one at infinity.
The exponent has modulus at most 1/(|u|−1), so the error from u is
at most |u|/(|u|−2) ≤ 2. We use 4 for slack. Conversely Dg(c) > 3
implies |F_n(c)| > 4, since otherwise |c| ≤ 4 and
|f_c(z)|+3 ≤ (|z|+3)² gives Dg(c) ≤ log 7.

**Choice of logarithm.** An accepted point has c = Z(w') for some
w' with |D(w'−w)−2πij| < 10^(−6) for an integer j. This follows by
taking a logarithm of the ratio, since 5/(exp(16)−5) < 10^(−6).
The initial point has a lift with j = 0. Suppose this has been proved
for the previous point, denoted for this paragraph by c,n,D,t,s,w'.
On the disc of radius t/10 about w', the preceding exterior error
bounds |F_n(Z(v))−exp(Dv)| by 4. Cauchy's estimate therefore gives

    |F'_n(c) Z'(w') − D exp(Dw')| ≤ 40/t,
    |Z'(w')| ≥ 0.999 D exp(s)/|F'_n(c)|.

The next point must pass the code's displacement test

    |c_new−c| < min(t/16, 3/10) D exp(s)/|F'_n(c)|.

Z is univalent on the disc of radius R = 0.999 min(t,3) about w'.
By Koebe growth its image of the subdisc of relative radius 0.14
contains the disc of radius R |Z'(w')| 0.14/(1.14)² about c. This
exceeds the allowed displacement, so c_new has a lift in that subdisc.
The new target differs in height by 0.5/D_new. Since D_new t ≤ 32,
the distance of this lift to the new target multiplied by D_new is
at most 0.14·32 + 0.5 + 2·10^(−6), strictly below 2π−10^(−6).
Thus j = 0 for this lift as well. This verifies the induction even
where the exponent doubles. The last step of each block gives
t = 16/D = 2^(−k) with n = k+5.

**Derivative error.** At reported samples the exact target w and the
accepted lift w' differ by less than 10^(−6)/D. Koebe distortion on
the disc of radius t about w (t ≤ 1/4) bounds the ratio of the two
|Z'| values between (1−r)/(1+r)³ and (1+r)/(1−r)³ for r = 10^(−6)/16.
At either lift the first Cauchy inequality above holds, and the
relative error of |F'_n Z'| from D exp(16) is at most
exp(10^(−6))−1 + 40/(16 exp(16)) < 2·10^(−6).
Combining the ratios gives relative error below 10^(−5) for the
reciprocal derivative. The code checks that the printed decimal
endpoints contain the entire computed ball widened by this amount.
