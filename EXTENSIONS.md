# The full orbit pattern and the Legendre twist

The results here extend the integral reducibility theorem in [the first proof guide](PLANE.md). We keep the notation $P_m,J_m,H,Q_z$ of that guide. All statements hold for $m\in\mathbb Z$ with $m\ne0,16$, without a square hypothesis.

## All four directions form one orbit

Put $w=(2-h)/(1+h)$ and $y=w+1=3/(1+h)$. Then $w^3(w+4)=m(w+1)$, equivalently

$$
y^4-6y^2+(8-m)y-3=0.
$$

There is no rational direction. If two directions formed a Galois-stable pair, let $s,b$ denote the sum and product of the two corresponding $y$'s. Put $d=s^2-b-6$. Subtraction of their equations, followed by reduction using the equations themselves, gives

$$
bd=-3,\quad s(b-d)=8-m.
$$

Thus $s^2((s^2-6)^2+12)=(8-m)^2$. Since $s$ is rational and the equation is monic with integral coefficients, $s$ is integral. Both $b,d$ are integral by their monic quadratic. Their product forces $s^2=4$ or $8$, hence $s=\pm2$, and then $m=0,16$. With no fixed direction and no stable pair, the four directions are one orbit. See [Quartic.lean](BoydCover/Quartic.lean) and [Directions.lean](BoydCover/Directions.lean).

## The nine-point action

If $P_m$ is irreducible, the points and directions have respective orbit sizes $9$ and $4$. Every orbit on flags projects onto both sets with constant fibre cardinalities. As the two numbers are coprime, this gives one orbit of size $36$. In particular a point stabilizer acts transitively on directions. If instead a point is rational, the same transitivity holds for its stabilizer by the preceding paragraph.

Fix such a point $x$. A stable subset $S$ of the eight other points would have the same score in every direction in the terminology of [the counting proof](PLANE.md). For $t=|S|$, this score is $t(t+3)/4$, and has the parity of $t$. This excludes $2\le t\le4$. A stable singleton would yield a stable pair by adjoining $x$. Applying the argument also to complements shows transitivity on the other eight roots. The proof gives both of the following.

* Outside the eight exceptional integral parameters the Galois action on the nine roots is doubly transitive.
* At each of the six regular exceptional parameters the polynomial factors as a rational linear factor times an irreducible octic.

See [Flags](BoydCover/Flags.lean), [Stabilizer](BoydCover/Stabilizer.lean), [Double](BoydCover/Double.lean) and [Octic](BoydCover/Octic.lean).

## Projective directions, sign and the twist

Write $\lambda=m/16$. The coordinate

$$
x=\frac{w^2}{4(w+1)}
$$

gives a bijection from the directions to the roots of

$$
3x^4+4(1+\lambda)x^3+6\lambda x^2-\lambda^2=0.
$$

The inverse has $w=(\lambda-x^2)/(x(x+1))$. Consequently every such $x$ has degree four over the rationals, even at the six regular exceptional parameters. This calculation applies to the three-division polynomial of $y^2=x(x+1)(x+\lambda)$. In particular there is no root in a quadratic extension.

The three lines of direction $h$ have labels $z,t,r$, the roots of $Z^3-3Z-h$. Their Vandermonde product $V=(z-t)(t-r)(r-z)$ satisfies

$$
V^2=27(4-h^2),\qquad
\left(V\frac{w^3(w+2)^2}{576(w+1)}\right)^2
  =\lambda x(x+1)(x+\lambda).
$$

This identifies the sign of the permutation on the three lines with the square-root character of the right side. See [Axis](BoydCover/Axis.lean) and [AxisDegree](BoydCover/AxisDegree.lean).

## Explicit model and symbol comparison

With $\lambda=u^2$, pass from $y^2=x(x+1)(x+u^2)$ to coordinates $s=u^2(x+u^2),Y=u^3y$. Then

$$
Y^2=s(s^2+a s+b),\quad a=\lambda(1-2\lambda),\quad b=\lambda^3(\lambda-1).
$$

The coordinates $X_0=s+a+b/s,\;Y_0=Y(1-b/s^2)$ are invariant under $(s,Y)\mapsto(b/s,-bY/s^2)$ and satisfy

$$
Y_0^2=X_0(X_0^2+2\lambda(2\lambda-1)X_0+\lambda^2).
$$

The target is [ABLR equation (1.1)](https://arxiv.org/pdf/2608.00615#page=4). Translate the image by $(0,0)$ using $X=\lambda^2/X_0,\;Y'=-\lambda^2Y_0/X_0^2$. On the source define

$$
v=(x+u^2)/y,\quad w'=\frac{u-y/(x+1)}{u+y/(x+1)},\quad R=vw',\quad S=-v/w'.
$$

Under the nonvanishing hypotheses in [Laurent](BoydCover/Laurent.lean), the torus coordinates satisfy $R+1/R+S+1/S+4u=0$, and the inverse change of coordinates printed in ABLR sends them to $X,Y'$. The polynomial identities and involution are in [Quotient](BoydCover/Quotient.lean).

Finally the integral Milnor symbol satisfies

$$
\{R,S\}=-2\alpha_u,\qquad
\alpha_u=\{v,w'\}+\left\{-1,\frac{u(x+1)+y}{x+u}\right\}.
$$

[Symbol.lean](BoydCover/Symbol.lean) proves this identity in an explicit presentation by bilinearity and Steinberg relations.

## The comparison interface

[CycleBridge](BoydCover/CycleBridge.lean) and [Projective](BoydCover/Projective.lean) isolate finite group implications. They require equality of projective direction data, sign agreement on a generating set, and the stated two-loop conditions on the action and the cocycles. They prove uniqueness up to translation and sign, hence equivalence of the fixed-point tests on any subgroup.

Those files have explicit hypotheses. The geometric realization by an étale Chern class, comparison with a Selmer lattice and conclusions about a Mahler-measure coefficient are outside the Lean verification.
