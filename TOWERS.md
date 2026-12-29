# Higher division fields and the quotient representation

This note separates the [checked rank-two construction](RANK-TWO.md), the [formal scalar criterion](BoydCover/ScalarTower.lean), and the additional mathematical interpretation using the usual elliptic-curve and class field theory. The latter interpretation is a written argument. In particular the representation on an elliptic Tate module and global reciprocity have not been constructed in this Lean package.

Use the same set of integers $m$ as in the rank-two construction, $\lambda=m/16$, and the curves

$$
E:Y^2=X(X+\lambda)(X+\lambda^2),\qquad E^*=E^{(-3)}.
$$

Write $B_n=\mathbb Q(E[3^n])$ for $n\ge1$. Thus $B_1=B$ by the three-division polynomial and [the coordinate-field identities](BoydCover/MarkedField.lean).

## Changing the base without lowering the degree

The four projective directions of $E[3]$ form one orbit. Their projective permutation group contains a double transposition. Indeed, a transitive finite permutation group on four points has a derangement by orbit counting, and a derangement is a double transposition or the square root of one. Take a linear lift $A$ of this double transposition in the Galois image on $E[3]$. Its square is scalar. If $A^2=I$, the map is diagonalizable over $\mathbb F_3$, contradicting the absence of a fixed direction. Hence $A^2=-I$. This yields an absolute automorphism $s$ acting as $-I$ on $E[3]$.

Take a root $x$ of $P_m$. By transitivity over $B$, choose an automorphism $t$ fixing $B$ and carrying $s(x)$ to $x$. On $E[3^n]$ the matrix of $ts$ reduces to $-I$ modulo three, so the matrix of

$$
u=(ts)^{3^{n-1}}
$$

is $-I$ modulo $3^n$. This follows by cubing successively. The element $u$ fixes $x$, and acts nontrivially on $B$ because it negates a nonzero $Y$ coordinate. In particular it moves another root $a$ of $P_m$, since the point splitting field contains $B$. It acts centrally on $B_n$.

For any other root $y$, double transitivity supplies $f$ with $f(x)=a$ and $f(u(y))=u(a)$. The commutator $(fu)^{-1}(uf)$ fixes $B_n$ and sends $x$ to $y$. Consequently $P_m$ stays irreducible over $B_n$. This argument and the noncommutative cubing step are formalized with explicit hypotheses in [Central](BoydCover/Central.lean) and [ScalarTower](BoydCover/ScalarTower.lean). The scalar-lifting idea has a broader literature, including [Pineda Montoya, §§2 and 10](https://hexagonmath.org/pdf/2612.02759v1).

Since $S=B(x)$ for the original splitting field, this proves linear disjointness of $S$ and $B_n$ over $B$. The extension $SB_n/B_n$ therefore has group $(\mathbb Z/3)^2$. The unramified property and complete splitting at three persist by base change. [Unramified class field theory](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=13) consequently gives a quotient of the ideal class group of $B_n$ of exponent three and order nine, killing the classes of all primes above three. In particular $9\mid h_{B_n}$ for every $n\ge1$.

## Identifying the action on the quotient

For completeness, the square-class calculation also explains which two-dimensional Galois module is obtained. This step uses a finite étale family and needs no conjectural identification of a regulator class.

Work over the $m$-line with $0,16$ and infinity removed. All the labels and roots in [the plane](PLANE.md) define finite étale sets there by the leading coefficient and separability checks. The nine-point plane is the ordinary affine plane over $\mathbb F_3$. To see this, choose two parallel classes as the rows and columns of a three-by-three array. Each of the six remaining lines is the graph of a permutation of three symbols. They are all distinct, and the six permutations are exactly $a\mapsto\pm a+c$. A collineation is affine because its values at three noncollinear points determine it by the third point on a line and intersections of parallels, and every affine frame can be sent to any other by an affine map.

Let $V$ be the translation space of this plane. The linear action on $V$ and the action on $E[3]\!(1)$ have identified projective directions via the [explicit label bijection](BoydCover/Axis.lean). After a linear identification their actions can differ only by a sign character, since $\mathrm{PGL}_2(\mathbb F_3)$ acts as the entire symmetric group on four directions. For a group element stabilizing $h$, the multiplier on the one-dimensional quotient of $V$ by direction $h$ is the sign of the permutation on its three parallel lines. The [Vandermonde formula](BoydCover/AxisDegree.lean) says that this multiplier is the character of the $Y$ coordinate of a generator of the corresponding line in $E[3]$. On the quotient of $E[3]\!(1)$ the multiplier is the same by the determinant formula from the Weil pairing and the fact that characters with values in $\mathbb F_3^\times$ equal their inverses.

Thus the sign character is trivial on every direction stabilizer. Triviality over the whole family follows as follows. The direction map $w\mapsto w^3(w+4)/(w+1)$ has geometric inertia of type $(3,1)$ at both $0$ and $16$, as follows by factoring the two special fibres. These two inertia generators fix directions and generate the geometric fundamental group in the finite image by comparison with the complex punctured sphere. Geometric transitivity on directions follows from connectedness of this degree-four rational map. Every arithmetic element can therefore be multiplied by a geometric element so as to fix a direction. The sign is trivial everywhere, and the resulting identification specializes to the stated parameters.

The subgroup fixing all oriented directions acts by translations. It has order nine on the fibre by the rank-two theorem, so it is the entire translation group. Conjugation on this group is therefore the action on $V$, which is $E[3]\!(1)=E^*[3]$. The twist by $-3$ leaves the division fields $B_n$ unchanged. Indeed the twisting character is the determinant on $E[3]$. A matrix congruent to $-I$ modulo three has determinant $1$ modulo three, so twisting introduces no new kernel at any level. Irreducibility of $E^*[3]$ follows from transitivity on the directions.

Consequently the elementary abelian quotient above is an $E^*[3]$ quotient, via Artin reciprocity and its compatibility with conjugation. This gives a family with multiplicity at least one for the component of the twisted curve in [Dainobu's Question 1.2](https://www.sciencedirect.com/science/article/pii/S0022314X24001434). It gives no exact formula for the multiplicity. The argument also handles primes above three by requiring the quotient to kill their classes. No assumption is made about the rank of either curve.
