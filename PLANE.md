# Why all factors of degree at most four can be excluded

Work over $\overline{\mathbb Q}$ and take $m\ne0,16$. Write

$$
F(X)=X^3+9X^2-27,\quad
A(z)=(z-2)^3(z+2),\quad H(z)=z^3-3z,\quad
J_m(h)=A(h)+m(h+1)^3.
$$

There are four **directions**, the roots $h$ of $J_m$. Each has three **lines**, indexed by $z$ with $H(z)=h$. Indeed

$$
(h+1)J_m'(h)-3J_m(h)=(h-2)^2(h+4)^2.
$$

None of $-1,2,-2,-4$ is a direction. This gives simplicity of the four roots and of the three roots above each one. [RootSets.lean](BoydCover/RootSets.lean) uses the usual polynomial derivative and separability.

## Equations of the lines

The three points on the line $z$ are the roots of

$$
\begin{aligned}
Q_z(X)={}&A(z)X^3 +9(z^4-5z^2+3z+1)X^2\\
 &+27(z-1)(z+1)(z-2)X -27(z-1)(z-2)(z+1)^2.
\end{aligned}
$$

Here are two ways to check the incidence data.

1. Reduce $Q_z(X)$ modulo $z^3-3z-h$, obtaining a quadratic in $z$. Its norm in the cubic algebra is

$$
J_m(h)F(X)^3-(h+1)^3P_m(X).
$$

The coefficient computation and adjugate in [LinePoint.lean](BoydCover/LinePoint.lean) prove directly that each point lies in the nine-point fibre.

2. In the sign convention of [CubRes.lean](BoydCover/CubRes.lean), the Bézout determinant of $Q_z$ and $Q_t$ is

$$
-3^{12}(z-t)^3 B(H(z),H(t)),
$$

where $B$ is the polynomial divided difference

$$
(h-k)B(h,k)=A(h)(k+1)^3-A(k)(h+1)^3.
$$

Consequently the determinant vanishes for different directions. On the diagonal the second factor is $(h+1)^2(h-2)^2(h+4)^2\ne0$. The determinant vanishes exactly when the two cubics have a common root. See [Incidence.lean](BoydCover/Incidence.lean) for the identities.

Therefore distinct parallel lines are disjoint and any two nonparallel lines meet. Fix a line. It has at most three roots and meets three disjoint lines of a different direction. It has exactly three points and all the intersections are singletons. This accounts for nine distinct roots of $P_m$ and so for all of them. Through each root there is one line in each direction. The other eight points split into four pairs along those lines. This proves the [affine-plane assertions](BoydCover/Plane.lean) without any monodromy assumption.

## The finite-geometry argument

Let $S$ be a nonempty subset of $t\le4$ points preserved by the Galois action. For each direction let $c_h$ be the sum of squares of the three line occupancies of $S$. Count ordered pairs on the same line, allowing equal points. Each equal pair contributes four and each unequal pair contributes one, so

$$
\sum_h c_h=t(t+3),\qquad c_h\equiv t\pmod2.
$$

Suppose there is no fixed direction. Each score that appears occurs at least twice, so the four scores fall into two equal pairs. Their total must be divisible by four. This rules out $t=2,3$. If $t=1$ the point is fixed.

When $t=4$ the possible occupancy patterns up to order are $(2,1,1),(2,2,0),(3,1,0)$ with scores $6,8,10$. The total is $28$, forcing two scores $6$ and two scores $8$. There are exactly two empty lines, and they are nonparallel. Their intersection is fixed. This proves that a stable subset of size at most four forces a fixed point or a fixed direction. The [count](BoydCover/Score.lean) and the [argument with permutations](BoydCover/Motion.lean) work for any grid satisfying the stated size and incidence conditions.

## Integral specialization

Every rational factor of degree between one and four supplies such a stable set. A point fixed by every automorphism of $\overline{\mathbb Q}/\mathbb Q$ is rational by the infinite Galois fixed-field theorem. The same holds for a fixed direction, by [Orbit.lean](BoydCover/Orbit.lean).

If $h$ is rational then $w=(2-h)/(1+h)$ satisfies

$$
w^3(w+4)=m(w+1).
$$

For integral $m$, this monic equation forces rational $w$ to be integral, and then $w+1$ divides $3$. The four possibilities yield only $m=0,16$. The same quartic excludes rational roots of the associated 3-division polynomial for all nonsingular integral parameters. See [Isogeny.lean](BoydCover/Isogeny.lean).

Now [the rational point classification](FIBRES.md) gives the six nonsingular exceptional integers. At $m=0$ the polynomial has a factor $X^6$, and

$$
P_{16}=(X^2-6X-18)^3(16X^3-9X^2-54X+54).
$$

These two specializations and all six rational roots are checked in [IntegralOrbit.lean](BoydCover/IntegralOrbit.lean).
