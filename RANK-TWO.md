# A rank-two quotient for a positive-density parameter family

Let $m$ be an integer satisfying one of the four conditions

$$
 m\equiv25\pmod{27},\qquad
 m\equiv27\pmod{243},\qquad
 m\equiv0\ \text{or}\ 1458\pmod{2187}.
$$

Omit $0,-964467,-2646,-2,25,27,1024$. The four conditions give $81+9+1+1=92$ distinct classes modulo $2187$. Thus the set of **parameters** has natural density $92/2187$. This count does not weight fields or elliptic curves up to isomorphism.

## Statement

Let $B$ be the compositum of the [oriented direction fields](FIELDS.md). Equivalently take all four roots $y$ of

$$
y^4-6y^2+(8-m)y-3=0
$$

and adjoin each $y$ together with a square root of $(y-1)(y+3)$. Write $S$ for the splitting field over $\mathbb Q$ of

$$
P_m(X)=m(X^3+9X^2-27)^3-729X^6(X+2)^2.
$$

**Theorem.** $B\subset S$ and $S/B$ is an elementary abelian extension of order nine. It is unramified at every finite prime. Every prime above three splits completely.

[EveryChart.lean](BoydCover/EveryChart.lean) gives the assembled statement for all four congruence conditions. [RankTwo.lean](BoydCover/RankTwo.lean) specifies the exact group and local conditions. [Compositum.lean](BoydCover/Compositum.lean) identifies the base and the field of all roots, and [MarkedField.lean](BoydCover/MarkedField.lean) identifies each marked field by its generators. All polynomial and group arguments are independent of any special-value conjecture.

The local assertions are stated for absolute automorphisms of $\overline{\mathbb Q}$, not by ideal factorization. For every nonarchimedean real absolute value $v$ the following implications hold for any such automorphism $g$ fixing $B$.

* If $v(3)=1$ and $v(gx-x)<1$ for all algebraic integers $x$, then $g$ fixes $S$ pointwise.
* If $v(3)<1$ and $v(gx)=v(x)$ for all $x$, then $g$ fixes $S$ pointwise.

The same implications hold for each corresponding degree-three extension of a marked octic field. The passage to ramification indices and to class groups below is a written consequence.

## Why the order is exactly nine

The affine-plane incidence argument and the [double transitivity theorem](EXTENSIONS.md) give actions of the absolute Galois group on the nine roots and four directions. Consider the kernel on the four directions and its image in the permutations of the nine points. Its index in the point permutation group divides $4!=24$. The order of the latter group is divisible by $9$. Consequently the kernel image has order divisible by three. [Cauchy's theorem](BoydCover/SmallTranslation.lean) gives a lift $u$ fixing every direction and permuting the points with exact order three.

Each oriented direction is specified by its parameter $h$ and its Vandermonde $V$. The three lines have distinct labels. An automorphism fixing every point fixes each label because two points determine a unique line. Thus $u^3$ fixes every label. But $V^2=27(4-h^2)$, so $u$ acts by a sign on $V$ and that sign must be positive. This shows $u$ fixes the whole base. As $u$ moves some point, conjugation and double transitivity supply elements fixing $B$ that carry any root to any other. See [CauchyPlane.lean](BoydCover/CauchyPlane.lean).

Conversely, if an automorphism fixes the base, it acts on each triple of labels by an even permutation. Its cube fixes all labels and therefore every point. If it fixes one point, it already fixes all the labels because it has a fixed line in every direction. Two nonparallel lines then recover each point. These arguments are in [AllDirections.lean](BoydCover/AllDirections.lean).

Thus a single point generates the whole splitting field over $B$ and has degree nine. The relative Galois group has order nine and exponent three, hence is abelian and noncyclic. The proof in [FullDegree.lean](BoydCover/FullDegree.lean) uses the fixed-field theorem with the point stabilizer.

## The complete local classification

The four congruence conditions above are necessary and sufficient for $P_m$ to have a root over $\mathbb Q_3$, including the omitted integers that satisfy them. The [formal local calculation](BoydCover/LocalList.lean) works also for $m\in\mathbb Z_3$ with the corresponding divisibilities. To check the charts, put $F(X)=X^3+9X^2-27$.

* For a root $x$ with $v_3(x)<0$, put $t=1/x$. The reciprocal equation is
  $m(1+9t-27t^3)^3=729t(1+2t)^2$.
  As $t\in3\mathbb Z_3$ the parameter is divisible by $2187$. Conversely for $m=2187s$, divide by $729$ and lift the simple root $t=0$ of the reduction. When $m\ne0$ the lifted reciprocal is nonzero. For $m=0$ there is a direct root.
* For an integral unit $x$, $F(x)$ is a unit. Reduction after dividing by $729$ forces $m/729\equiv0,-1\bmod3$. For $m=-729+2187s$ the reduced equation has a simple root at $x=-1$.
* For $x=3u$, the equation is $m(u^3+3u^2-1)^3=27u^6(3u+2)^2$. When $u\equiv0\bmod3$, this forces $2187\mid m$. When $u\equiv1\bmod3$, [the first chart](FIBRES.md) gives exactly $m\equiv25\bmod27$.
* For $u=-1+3w$, both $u^3+3u^2-1$ and $u^6(3u+2)^2$ are congruent to one modulo nine. Hence $m=27+243s$. Taking the difference of the two sides and dividing by $-243$ gives an integral polynomial reducing to $-w-s$. This lifts for every $s$.

See [Lift27](BoydCover/Lift27.lean) and [Lift729](BoydCover/Lift729.lean). Outside three, the reduction argument on a triple applies to every direction. At three we use integral approximations to a root of the product of $P_m$ and its reciprocal, allowing either chart. The argument with a uniform positive lower bound in [the octic proof](FIELDS.md) gives a fixed root for each decomposition automorphism, and the action fixing $B$ is free. See [FullLocal](BoydCover/FullLocal.lean) and [EveryChart](BoydCover/EveryChart.lean).

## Class groups and division fields

The following are written mathematical consequences of the verified field and automorphism statements. For finite Galois extensions, the usual absolute inertia and decomposition groups surject onto the finite ones. This follows by restriction in finite normal towers and passage to inverse limits. In finite towers, transitivity on primes gives the assertion for decomposition groups and the surjectivity of the lower residue-field Galois map gives it for inertia. See [Milne, Algebraic Number Theory, Chapters 7–8](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=141). A real place cannot ramify in a Galois extension of odd degree. [Class field theory, Milne, version 4.03, Theorem 0.4](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=13) now yields

$$
\operatorname{Cl}(B)/\langle[\mathfrak p]\mid \mathfrak p\mid3\rangle
\ \twoheadrightarrow\ (\mathbb Z/3)^2.
$$

In particular $9$ divides the class number and the $3$-rank is at least two.

For $\lambda=m/16$ let $E$ be the curve $Y^2=X(X+\lambda)(X+\lambda^2)$. By the usual elliptic-curve division-polynomial formula, the coordinates in [MarkedField](BoydCover/MarkedField.lean) generate $\mathbb Q(E[3])$. Indeed $X/\lambda$ is a root of the three-division polynomial of the untwisted curve. These four roots are distinct, and the opposite $Y$ coordinates are obtained just by negation. Thus the displayed class-group consequence applies to the full three-division field. The Lean theorem uses explicit coordinates and the quartic equation in place of the elliptic-curve torsion API.

The class-group questions here are related to [Dainobu, Questions 1.1 and 1.2](https://www.sciencedirect.com/science/article/pii/S0022314X24001434), [Prasad and Shekhar](https://arxiv.org/abs/1912.12928), and [class-group statistics for torsion fields](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/AC72BC727F7F6FAC64DB749849915900/S1446788724000156a.pdf). This gives an explicit parameter family at $p=3$ with no rank assumption. It does not determine all multiplicities or address arbitrary elliptic curves.
