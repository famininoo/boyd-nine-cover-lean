# Context, earlier results and scope

## Relation to Boyd's family

For the Laurent polynomial $X+X^{-1}+Y+Y^{-1}+k$, use $m=k^2$ and $\lambda=m/16$. The auxiliary curve

$$
E_\lambda:\quad y^2=x(x+1)(x+\lambda)
$$

is the Legendre-type model used in the regulator approach to this family. For the tame symbol element and its 2-adic regulator, see [Dummigan, Golyshev, de Jeu and Kerr, Proposition 10.2 and Theorem 10.8](https://arxiv.org/pdf/2605.11100#page=29). For the arithmetic data, see [Alfarano, Bianucci, Lalín and Ringeling, §3.5](https://arxiv.org/pdf/2608.00615#page=14), abbreviated ABLR. They study integral $m$ of either sign, and observe a special role for the residue class $25$ modulo $27$ in divisibility by three.

The motivation for the degree-nine map is a proposed mod-three regulator torsor over the $\lambda$-line ramified at $0,1,\infty$. The proposed cycle types are respectively $(6,2,1)$, $(3,3,1,1,1)$ and $(3,3,3)$. Normalizing the first three points over zero gives

$$
\lambda(t)=C\,t^6(t-1)^2/(t^3+at^2+bt+c)^3.
$$

The two triple points over $1$ have a monic quadratic as their polynomial. The corresponding derivative identity and the two critical-value equations are explicit in [the formal passport](BoydCover/BelyiCertificate.lean). [Elimination](BoydCover/BelyiElimination.lean) forces

$$
a=-9/2,\quad b=0,\quad c=27/8,\quad C=-729/32.
$$

After $X=-2t$, the resulting fibre at $\lambda=m/16$ is precisely $P_m(X)=0$. All assertions about this polynomial can be read independently of the regulator interpretation.

A second connection is algebraic. For $\lambda=m/16$, the polynomial
$3x^4+4(1+\lambda)x^3+6\lambda x^2-\lambda^2$
is the usual 3-division polynomial of $E_\lambda$. The transformation $w=(\lambda-x^2)/(x(x+1))$ sends every nondegenerate rational root to $w^3(w+4)=m(w+1)$, exactly the quartic governing the directions of the nine-point plane. The formal [rational-root calculation](BoydCover/Isogeny.lean) covers the degenerate coordinates as well.

The results connect the observed congruence with an exact local and global statement about an explicit polynomial. Establishing the geometric torsor interpretation of a Chern class, Selmer comparisons and a normalized special-value determinant would be separate steps in an argument for the valuation of the ABLR coefficient. We claim none of these steps as verified here.

## Earlier Diophantine work

The list for $x^3-3xy^2-y^3=1$ goes back to Ljunggren. [Tzanakis, Theorem 2](https://users.math.uoc.gr/~tzanakis/Papers/x%5E3-3xy%5E2-y%5E3%3D1.pdf#page=7) gives a proof through a related Mordell equation and describes earlier work using units in a sextic field. Both lists used here appear in [Hoshi, Theorem 1.5 and Table 1](https://arxiv.org/pdf/0810.3374#page=3) for the parameter zero, with the cases of vanishing $xy(x+y)$ added directly. The cubic covariant identity in [SolvedThree](BoydCover/SolvedThree.lean) is classical. The formal proof uses [Mathlib's exponent-three theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/FLT/Three.lean).

The [proof here](THUE.md) derives the needed unit dependence by elementary compact-box estimates and carries out a relative norm calculation in triples of integers. It needs no fundamental-unit table, class-number computation or Thue oracle. In the application, the two solution lists control integral fibres. Excluding factors of larger degree requires the [explicit incidence calculation and finite geometry](PLANE.md). The exact denominator cancellation, prime restriction, sharp thresholds and 3-adic lifting are separate results. This description distinguishes the content of the development from prior work without asserting publication priority.
