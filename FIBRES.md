# Rational preimages and a sharp denominator bound

Write $x=a/c$ with $c>0$ and $(a,c)=1$. For a rational parameter $m$, use $m=n/s$ with $s>0$ and $(n,s)=1$. Put

$$
U=a^3+9a^2c-27c^3,\quad R=(a+2c)^2 c,\quad
f(x,y)=x^3-3xy^2-y^3.
$$

The equation $P_m(x)=0$ gives

$$
nU^3=s(9a^2)^3 R,\qquad (U,R)=1.
$$

For the last assertion, $U$ reduces to $a^3$ modulo $c$ and to $c^3$ modulo $a+2c$.

* If $3\nmid a$ then $(U,9a^2)=1$, so $s=|U|^3$.
* If $a=3d$ put $V=d^3+3d^2c-c^3$. Then $U=27V$ and $(V,d)=1$. Here $3\nmid c$ and $9\nmid V$, as is seen modulo $9$. Cancelling $27^3$ gives $nV^3=s(3d^2)^3 R$. Thus $s=|V|^3$ when $3\nmid V$, and $s=|V/3|^3$ otherwise.

See [WideNorm.lean](BoydCover/WideNorm.lean). In each case $s=b^3$ with $b$ prime to $3$ and $b\mid U$.

For any prime $p\mid b$ the equality $U=f(a+3c,-3c)$ gives a root $t$ of $t^3-3t-1=0$ in the field with $p$ elements, since $p\nmid 3c$. In its algebraic closure take a root $z$ of $z^2+tz+1=0$. Then $z^6+z^3+1=0$ and $z$ has exact order $9$. Frobenius carries $z$ to $z$ or $z^{-1}$. Thus $p\equiv\pm1\bmod9$. The smallest possibility is $17$. At $x=2$ one obtains $m=746496/4913$ in lowest terms. These are [the finite-field argument](BoydCover/Cyclo.lean) and [the sharp bound](BoydCover/WideSplit.lean).

When the denominator is $1$, either $U=\pm1$ or $V\mid3$ in the respective cases. Since $V=f(d+c,-c)$, [two Thue lists](THUE.md) suffice. The sign reversal $(x,y)\mapsto(-x,-y)$ handles negative right-hand sides. The [Lean proof](BoydCover/WideClass.lean) gives all pairs.

| $m$ | Rational $x$ |
|---|---|
| $-964467$ | $-9$ |
| $-2646$ | $3/2$ |
| $-2$ | $-3/2$ |
| $0$ | $0,\ -2$ |
| $25$ | $3$ |
| $27$ | $-3$ |
| $1024$ | $-6$ |

The same table applies to all rational $m$ with denominator less than $4913$ and to every rational $m$ whose denominator has no prime divisor congruent to $1$ or $-1$ modulo $9$.

## The square subfamily

For $m=k^2$ in lowest terms the denominator of $m$ is the square of the denominator of $k$. Since it is also a cube, the denominator of $k$ is a cube with the stated prime restriction. The bound $4913$ applies directly to $k$, attained at $x=21/4$ and $k=19894/4913$. [The Lean proof](BoydCover/Split.lean) checks this by a separate reduction through $y^2=x^3+9x^2-27$, including all cancellation at $3$.

## The 3-adic test

Suppose $m\in\mathbb Z_3^\times$. Any root in $\mathbb Q_3$ is integral. Otherwise the reciprocal equation reduces to $m=0$ in the residue field. A first reduction forces $x=3u$. Divide the resulting equation by $3^9$ to obtain

$$
m(u^3+3u^2-1)^3=27u^6(3u+2)^2.
$$

It follows that $u\equiv1\bmod3$. Set $u=1+3w$. The equation becomes

$$
(1+3w)^6(5+9w)^2=m(1+9w(1+w)^2)^3.
$$

The left side is congruent to $25$ modulo $27$, and the factor multiplying $m$ is congruent to $1$. With $m=25+27s$, subtract the right side and divide by $27$. The remaining integral polynomial reduces to $w+w^3-s$, with formal derivative $1$ and a unique root in the residue field. [Hensel lifting](BoydCover/Hensel25.lean) and the [inverse reduction](BoydCover/Local25.lean) give the unique root over $\mathbb Q_3$.

For integer $m\equiv25\bmod27$ the rational point table leaves exactly three exceptions, $-2,25,1024$. Otherwise $P_m$ is [irreducible over the rationals](BoydCover/LocalGlobal.lean).
