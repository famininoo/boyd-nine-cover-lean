# Two discriminant-81 Thue equations

Let $f(x,y)=x^3-3xy^2-y^3$. The two solution lists below are classical. This guide explains the proof formalized in this repository. No list is supplied as an axiom.

| Right-hand side | All integral pairs |
|---|---|
| $1$ | $(1,0),(0,-1),(-1,1),(2,1),(1,-3),(-3,2)$ |
| $3$ | $(-1,-1),(-1,2),(2,-1)$ |

## Right-hand side one

Write $C=\mathbb Z[\theta]$, $\theta^3=3\theta+1$. [Cubic.lean](BoydCover/Cubic.lean) implements the three integral coordinates, multiplication, adjugation and norm. Reduction modulo $2$ is a field. Consequently a triple of norm zero is divisible by every power of $2$ and vanishes. This supplies cancellation.

We use [an elementary rank bound](BoydCover/Rank.lean). Suppose a commutative group has two additive real logarithms whose simultaneous bounded boxes contain only finitely many elements. For any three elements there is a nontrivial multiplicative relation with integral exponents. Choose a real dependence of the three pairs of logarithms with one coefficient normalized to $1$. Multiply the coefficients by successive natural numbers and round down. These exponent triples are all different, and their products have bounded logarithms. A collision proves the claim. A relation can be divided by $2$ until at least one exponent is odd provided the target condition on the product is inherited from its square.

For norm-one units in $C$, take the logarithms of the absolute values at two real roots. The third is then bounded as well, and interpolation bounds all integral coordinates. Exact details are in [Arch.lean](BoydCover/Arch.lean). A square equal to $1$ forces the unit to be $1$ since $-1$ has norm $-1$.

The order-three rotation $(x,y)\mapsto(y,-x-y)$ preserves $f$. Modulo four, one of the three rotations has residue $(1,0)$ or $(2,1)$. Let $\alpha=x-y\theta$ after this rotation. Apply the rank bound to $\alpha,\theta,-1-\theta$, all of norm one. Removing even exponents from a primitive relation yields a square among

$$
\alpha^i\theta^j(-1-\theta)^k,\qquad i,j,k\in\{0,1\},
\qquad i+j+k>0.
$$

The eight possible squares modulo four, obtained from triples modulo two, exclude $j=1$ and $k=1$. Hence $\alpha$ is a square in the group of norm-one units. See [Squares.lean](BoydCover/Squares.lean).

Write $\alpha=\beta^2$, $\beta=u+v\theta+w\theta^2$. The missing quadratic coefficient gives

$$
v^2+2uw+3w^2=0.
$$

### The relative norm obstruction

Put $D=3\theta^2-3$. Consider the commutative group

$$
P+Q\sqrt D,\qquad P,Q\in C,\qquad P^2-DQ^2=1.
$$

At two real embeddings $D$ is positive. Take the logarithms of the absolute values there. Taking the conjugates replaces values by their reciprocals, so bounded logarithms bound both coordinates. At the third embedding $D<0$ gives bounds directly. Interpolation supplies finiteness again. The condition $Q=0$ holds for a unit whenever it holds for its square, since $P$ cannot vanish. See [Pell.lean](BoydCover/Pell.lean).

If $Q$ is divisible by $2$ then $P\equiv1\bmod2$. For an integer $j\ge1$ and $Q$ divisible by $2^j$, call $Q/2^j\bmod2$ its direction at level $j$. At a common level these directions add under multiplication. Squaring carries each direction to the same direction at the next level because the new coordinate is $2PQ$. The following two units have directions $(0,1,0)$ at level two and $(1,1,1)$ at level one.

| $P$ | $Q$ |
|---|---|
| $(31,72,-48)$ | $(16,36,-24)$ |
| $(73,258,138)$ | $(26,94,50)$ |

Given a third unit with even $Q$, move all three by squaring to a common level. The rank bound gives a product with $Q=0$ and at least one odd exponent. The third direction therefore has equal first and third coordinates. In particular a relation $QT=kX$, where $T\equiv1\bmod2$, $k$ is an even rational integer and $X$ has unequal first and third coordinates modulo $2$, forces $k=0$. These steps are proved in [Scale.lean](BoydCover/Scale.lean) and [Direction.lean](BoydCover/Direction.lean).

### Applying the obstruction

The conic identity gives the relative unit

$$
g=\frac{(\beta-wD)+(v-w\theta)\sqrt D}{\beta}.
$$

If $w$ is even then $u$ is odd and $v$ even. Write $w=2a,\ v=2b$. The factors of $a(-u-3a)=b^2$ are coprime by the norm identity. If $a$ is odd then either $a$ is a positive square and $-u-3a$ is a square, excluded modulo $3$, or $a$ is a negative square, excluded modulo $4$. Thus both $a,b$ are even. Now $Q\beta(u+3a)=v(u+3a+b\theta)$, where $Q$ denotes the second coordinate of $g$. The obstruction gives $v=0$, hence $w=0$ and $u=1$.

For odd $w$, both $v,w$ are odd and $u$ is even. Choose $c=\pm1$ with $4\mid v-cw$, and put $e=-2+c\theta+\theta^2$. Let $g_c$ be the expression for $g$ at $(-2,c,1)$. Even when $N(e)=9$, the cube $g_c^3$ is integral, as checked by its two explicit coefficients in [Transfer.lean](BoydCover/Transfer.lean).

Use $p=\beta-wD,\ q=v-w\theta,\ r=e-D,\ s=c-\theta$ and $B=\theta+\theta^2$. The second coordinate of $g^3/g_c^3$ satisfies

$$
\begin{aligned}
Q\,B w\beta^3e^3 ={}&(v-cw)B
\left(wr+\left(\tfrac{v+cw}{2}-w\theta\right)s\right)\\
&{}\cdot\left(3(pr-Dqs)^2+D(qr-ps)^2\right).
\end{aligned}
$$

The multiplier of $Q$ reduces to $1$ modulo two and the multiplier of $v-cw$ reduces to $1+\theta$. Thus $v=cw$. The conic gives $u=-2w$, and the norm condition forces $c=-1,\ w=1$. See [Conic.lean](BoydCover/Conic.lean). Squaring the two resulting triples and undoing the rotations proves the [first list](BoydCover/SolvedOne.lean).

## Right-hand side three

With $H=x^2+xy+y^2$ and $G=x^3+6x^2y+3xy^2-y^3$, the identity $G^2+3f^2=4H^3$ gives

$$
(9+G)^3+(9-G)^3=(6H)^3.
$$

Mathlib's proof of Fermat's last theorem for exponent three forces $G=\pm9$, since $H\ne0$. Thus $H=3$, giving the [second list](BoydCover/SolvedThree.lean) by a finite check.
