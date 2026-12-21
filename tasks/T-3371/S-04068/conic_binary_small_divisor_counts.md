# Exact affine counts for binary total-four and forbidden divisors

Let `q=2^m` and write `I2=[2 divides m]` and `I3=[3 divides m]`. The row indices below are zero-based in the arrays of `conic_binary_divisors.json`. All counts are for the entire affine curve over `F_q`. A point of intersection is included in each curve that contains it.

| Chart | Number of total-four curves | Sum of their affine counts | Sum of forbidden affine counts |
|---|---:|---|---|
| `same_cycle` | 36 | `36q-18-12I2-18I3` | `7q-1+2q I2` |
| `different_shared` | 4 | `4q-2-6I2` | `7q-2` |
| `different_four_cycle` | 0 | `0` | `6q` |
| `different_long_path` | 4 | `4q+1-6I2-6I3` | `8q+1-2I2` |

With the marking divisors (12,4,8,2), the total-four curve contribution to the number of unmarked supports divided by (G=q(q^2-1)) is

```text
q - 1/4 - (11/12) I2 - (3/4) I3.
```

This expression applies before the finite intersection corrections. It uses a further division by `binom(4,2)=6` for the center pairs of each support.

## Same-deletion six-cycle chart

Every total-four curve is `A(x)y+B(x)=0` with coprime coefficients in `F_2[x]`. It has one point over each `x` that is not a root of `A`, and none over the roots. The denominator groups are

| `A(x)` | Zero-based row indices | Affine count per row |
|---|---|---|
| `1` | 5, 10, 12, 13, 31, 40, 41 | `q` |
| `x` | 14, 16, 20, 21, 22 | `q-1` |
| `1+x` | 6, 28, 35 | `q-1` |
| `x^2` | 23, 24, 26, 27 | `q-1` |
| `1+x^2` | 4, 32 | `q-1` |
| `x+x^2` | 15 | `q-2` |
| `1+x+x^2` | 3, 7, 9, 30, 36, 37 | `q-2I2` |
| `x^3` | 18, 25 | `q-1` |
| `1+x+x^3` | 2, 8, 29 | `q-3I3` |
| `1+x^2+x^3` | 11, 33, 39 | `q-3I3` |

The quadratic and both cubics in this table have no roots in `F_2`, so their distinct roots appear exactly when their degrees divide `m`.

## Different deletions with a shared chord

| Row | Equation | Affine count |
|---:|---|---|
| 0 | `1+y+y^2+xy` | `q-1` |
| 8 | `1+y+xy+x^2y^2` | `q-2I2` |
| 20 | `1+xy+x^2y+x^2y^2` | `q-1-2I2` |
| 27 | `y+x+xy+xy^2` | `q-2I2` |

Rows 0 and 27 are linear in `x`. In row 8 one has `y!=0` and the substitution `z=xy` gives `y=z^2+z+1`. Every `z` is possible except the roots of this last quadratic. In row 20 both original coordinates are nonzero and the same substitution gives `xz=z^2+z+1`. Its forbidden parameters are zero and the two quadratic roots when present.

## Different deletions with a long path

| Row | Affine count |
|---:|---|
| 17 | `q-2I2` |
| 21 | `q-2I2` |
| 31 | `q-3I3` |
| 41 | `q+1-2I2-3I3` |

Row 17 is `y^2+(1+y+y^2)x=0`. In row 21, `x^2+(y+y^2)x+y^2=0`, there is one point at `y=0`. Elsewhere set `x=uy` to obtain `uy=u^2+u+1`. The allowed parameters are the nonzero `u` other than the two quadratic roots when present.

In row 31 translate `x=1+A,y=1+B`. The equation becomes `B^3+A^2B+A^2B^2+A^3=0`. At `A=0` there is one point. Elsewhere put `B=tA` and divide by `A^3` to get

```text
t^3+t+1+t^2 A=0.
```

This gives one `A` for each nonzero `t` other than the three cubic roots when present.

For row 41 the same translation gives `B^3+B^4+AB^2+A^2B^2+A^2B^3+A^3=0`. There are two points at `A=0`. With `A!=0` substitute `B=tA` to get

```text
t^3 A^2 + (t^4+t^2) A + t^3+t^2+1=0.
```

There is no solution for `t=0` and one for `t=1`. For other `t` write `U=t^3A/(t^4+t^2)`. Then

```text
U^2+U = (t^3+t^2+1)/(t(t+1)^4)
      = 1/t + 1/(t+1) + 1/(t+1)^4.
```

The last two terms sum to the Artin–Schreier coboundary of `t/(t+1)^2`. Thus the equation has two solutions exactly when the absolute trace of `1/t` is zero. Inversion permutes the field away from 0 and 1, giving `q/2-1-I2` such values of `t`. Subtract the `3I3` solutions with `A=0` supplied by the cubic `t^3+t^2+1`. Adding the two axis points and the solution at `t=1` yields the formula.

## Forbidden curves

For the same-cycle chart, the vertical row `1+x+x^2=0` gives `2q I2`. The row `1+x+xy+x^2=0` gives `q-1` and the six other rows each give `q`. For the shared-chord chart the rows `1+xy=0` and `1+x^2y=0` give `q-1`, with `q` for each of the other five rows. All six forbidden four-cycle rows are graphs or vertical lines of size `q`.

For the long-path chart the only forbidden curve whose count can differ from `q` is

```text
x^2+(y+1)x+y^3=0.
```

It has one point at `y=1`. Elsewhere put `v=y+1` and `x=uv` to obtain

```text
u^2+u = (v+1)^3/v^2 = v+1+1/v+1/v^2.
```

The last two terms form a coboundary. Equivalently, on this open part the shifted variable `u+1/v` parametrizes the equation by `y=(u+1/v)^2+(u+1/v)`. The restriction `y!=1` excludes exactly `2I2` parameters. Together with the one special point, this gives `q+1-2I2`.

For an independent check on the forbidden intersections, the excess of the sum of forbidden point counts over the size of their union is `9+10I2`, `8+2I2`, `8`, and `13+2I2` in the four charts, respectively. These excesses also follow by subtracting the exact admissible chart sizes from `q^2` and comparing with the table.

Run `python work/conic_binary_small_divisor_counts.py --degree M` to evaluate each formula at `q=2^M`. Without a degree, it prints the coefficient functions. The script uses the standard library, verifies the polynomial and Artin–Schreier identities, and independently counts points with its own binary field arithmetic. Running with `--check-through 8` verifies every selected divisor and every forbidden union over all eight fields through `F_256`.
