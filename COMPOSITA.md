# Independent extensions in finite composita

This note records a written application of the [single-field theorem](INERTIA.md). The Lean package verifies the arithmetic progressions, the separation argument with explicit hypotheses on automorphisms and the individual extension degrees. Constructing the required inertia elements by ramification theory and passing to class groups are written steps.

Fix any positive integer $r$ and distinct primes $p_1,\ldots,p_r\ge7$. Take any sufficiently large positive integers $k_i>32$ satisfying

$$
k_i\equiv5\pmod{27},\qquad k_i\equiv p_i\pmod{p_i^2},
\qquad k_i\equiv5\pmod{p_j}\quad(j\ne i).
$$

[Progressions.lean](BoydCover/Progressions.lean) gives such parameters above any specified bound. Put $m_i=k_i^2$, and use $S_i,B_i$ for the [splitting and full coordinate fields](RANK-TWO.md) at $m_i$.

## Separating the Galois actions

For each $i$ choose an inertia group at $p_i$ inside the absolute Galois group. These are the relevant facts.

1. The equation $w^3(w+4)=m_i(w+1)$ has one simple residue root at $-4$ and three roots reducing to $0$. The latter three have valuation $2/3$ since $v_{p_i}(m_i)=2$. Thus some inertia element $s$ moves a direction. It must move a point since the direction field is contained in the splitting field of the points.
2. In reciprocal coordinates the nine-point polynomial is
   $m_i(1+9t-27t^3)^3-729t(1+2t)^2$.
   At $t=0$ its reduction has nonzero derivative. Hensel lifting gives a $p_i$-adic point, fixed in particular by $s$.
3. For $j\ne i$, $m_j\equiv25\bmod p_i$, so $m_j(m_j-16)$ is a unit. The reduction of $P_{m_j}$ is separable. In fact at a repeated root the logarithmic derivative calculation forces $(X^2-6X-18)^2=0$, and the displayed factorization of $P_{16}$ in [the plane argument](PLANE.md) then forces $m_j=16$ in the residue field. The factors $X,X+2$ and $X^3+9X^2-27$ cannot vanish at a root here. Thus $s$ fixes every root in the other fibres.

These are the hypotheses called *separates* in [Separate.lean](BoydCover/Separate.lean). To see how they suffice, let $x$ be fixed by $s$ and let $a$ be a point moved by $s$ in the same fibre. Choose $g$ fixing $B_i$ and carrying $x$ to $a$. The commutator $(gs)^{-1}(sg)$ moves $x$, fixes $B_i$ and is trivial on all other fibres. By double transitivity, its conjugates can realize any prescribed move between two distinct points of the $i$-th fibre. Their actions still fix all other fibres.

Consequently a root from the $i$-th fibre has degree nine over the compositum of $B_i$ and all other splitting fields. This [degree statement](BoydCover/MultiField.lean) is formalized under the indicated separating-automorphism hypotheses. Over $B_1\cdots B_r$ adjoin one root from each fibre in succession. Each step has degree at most nine and still has degree at least nine over the larger field just considered, so the joint degree is $9^r$. Restriction identifies the joint group with the full product of the individual groups. At finite places unramified extensions stay unramified after base change, and the splitting at three persists. The [class field consequence](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=13) is a quotient

$$
 \operatorname{Cl}(B_1\cdots B_r)/\langle[\mathfrak p]\mid\mathfrak p\mid3\rangle
   \ \twoheadrightarrow\ (\mathbb Z/3)^{2r}.
$$

## Higher levels

As a further written consequence, replace each $B_i$ by an arbitrary finite level $B_{i,n_i}$ of its three-power division tower. At $p_i$ all other curves have good reduction, so inertia acts trivially on their higher levels by [Néron–Ogg–Shafarevich](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=217). The first commutator above can act on the higher $i$-th level. To eliminate this action, take its commutator with a lift of the scalar $-I$ on $B_{i,n_i}$ as in [the tower argument](TOWERS.md). The result acts trivially on every higher base and on the other splitting fields. On the $i$-th translation group the scalar acts by inversion. This follows either from the module identification in the tower note or by observing that it transposes two labels in each triple, so it inverts each of the cyclic quotients on parallel lines. These quotients together detect every translation. As a nonzero translation has order three, the second commutator is still nonzero there. Conjugating again gives the same full product over the higher base.

For related work on joint class-number divisibility and scalar conditions see [Pineda Montoya, §10](https://hexagonmath.org/pdf/2612.02759v1#page=14). The construction above supplies explicit congruence families at three, with no rank or special-value input.
