# The extra class at three

The local root test and the unramified extension construction have different hypotheses. A root of the degree-nine polynomial over the local base field forces triviality on the entire decomposition group after fixing the oriented directions. For the inertia group alone there is one more class that we can treat.

## Parameters and degrees

Take $m$ in one of the following classes, omitting $-964467,-2646,-2,0,25,27,1024$.

| Condition | Number of classes modulo 2187 | Conclusion at three |
|---|---:|---|
| $m\equiv25\bmod27$ | 81 | Split |
| $m\equiv27\bmod243$ | 9 | Split |
| $m\equiv0\bmod2187$ | 1 | Split |
| $m\equiv1458\bmod2187$ | 1 | Split |
| $m\equiv729\bmod2187$ | 1 | Unramified |

The resulting parameter density is $93/2187=31/729$. For every remaining parameter, each of the four oriented fields admits the [cyclic cubic extension](FIELDS.md) and their compositum admits the [elementary abelian extension of degree nine](RANK-TWO.md). Both kinds of extensions are unramified everywhere. The statement in [PositiveDensity.lean](BoydCover/PositiveDensity.lean) uses the absolute inertia criterion at all finite places. These are sufficient parameter classes for the unramified construction. We make no claim that they are necessary.

For $m=k^2$ this gives the classes $0,5,22$ modulo $27$, with $k=0,\pm5,\pm32$ excluded. In particular the three-division field conclusion applies at density $1/9$ among positive integers $k$, independently of the Mordell–Weil rank. The resulting group and the [tower argument](TOWERS.md) give $3$-rank at least two for the class groups in this family. The finite congruence tests for integral $k$ are formalized as well. The local root condition for a square is exactly

$$
81\mid k \qquad\text{or}\qquad k\equiv\pm5\bmod27.
$$

## The argument at three

Here is the new step in [Wild.lean](BoydCover/Wild.lean). Fix an absolute value over three, assume $729\mid m$ and let $h$ be a direction. Thus

$$
(h-2)^3(h+2)=-m(h+1)^3.
$$

If $|h+2|<1$, then $|h-2|=1$, so $|h+2|\le |3|^6$. Otherwise

$$
|h-2|\le |3|^2 |h+1|\le |3|^2\max(|h-2|,|3|),
$$

which gives $|h-2|\le |3|^3$. Let $z,t,r$ be the three roots of $Z^3-3Z=h$. In the second case use $Z^3-3Z-2=(Z-2)(Z+1)^2$. If $|z-2|>|3|$ the absolute value of the product exceeds $|3|^3$, which is impossible. In the first case use the same identity with signs reversed. There is therefore a common $c=2$ or $-2$ such that

$$
(z-c)/3,\quad(t-c)/3,\quad(r-c)/3
$$

are all locally integral. Their sum is the unit $-c$. If an inertia automorphism permuted the three labels cyclically, the three displayed elements would have equal reductions. Their sum would reduce to zero, a contradiction. Fixing the oriented field excludes odd permutations. Thus the restriction of inertia is trivial.

Away from three the unscaled argument of [the octic proof](FIELDS.md) applies. [Inertia.lean](BoydCover/Inertia.lean) verifies local integrality from the monic label equation and combines the two arguments with the local root test.

## A written distinction between inertia and decomposition

For $m=729u$ with $u\equiv1\bmod3$ one can also see why the last row requires a separate argument. The following exact decomposition statement is a written deduction in addition to the formalized unramified result.

In the direction equation $w^3(w+4)=m(w+1)$ there is a simple root modulo three at $w=-4$. The quartic has discriminant $-27m^2(m-16)^2$. After splitting off the lifted root, the remaining cubic has nonsquare discriminant. If irreducible, it cannot give an unramified cubic field, since that would be Galois. Thus it is totally ramified, and the splitting field requires at most one further quadratic extension. A reducible cubic has splitting field of degree at most two. All the orientation coordinates involve only further square roots, so the local residue degree in the full base is prime to three.

The other three roots $w$ have valuation two, normalized by $v_3(3)=1$. Put $w=9q$. Then $q\equiv1$ in the residue field, and $h-2=-27q/(9q+1)$. Writing $z=2+3a$ gives

$$
a(a+1)^2=-q/(9q+1).
$$

The reduced polynomial $a(a+1)^2+1$ has no root over $\mathbb F_3$ and stays irreducible over residue extensions of degree prime to three. Thus at least one line quotient is locally nontrivial. Since the unramified relative Galois group is elementary abelian of exponent three, the decomposition group at each prime over three in the full extension has order three. The corresponding complete splitting statement is restricted to the first 92 classes.
