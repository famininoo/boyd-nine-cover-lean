# An integral specialization theorem for a degree-nine cover

This AI-assisted Lean 4 development classifies the reducible integral members of the family

$$
P_m(X)=m(X^3+9X^2-27)^3-729X^6(X+2)^2.
$$

**Theorem.** For $m\in\mathbb Z$, $P_m$ is reducible over $\mathbb Q$ precisely for

$$
\boxed{-964467,\;-2646,\;-2,\;0,\;16,\;25,\;27,\;1024.}
$$

Consequently $P_{k^2}$ is irreducible for every integer $k$ outside $0,\pm4,\pm5,\pm32$. The proof constructs the twelve lines of an affine plane directly on the roots. It excludes quadratic, cubic and quartic factors without a search over coefficients. See [the Lean statement](BoydCover/IntegralOrbit.lean) and [the proof](PLANE.md).

## Elementary abelian extensions over the full coordinate field

The complete criterion for a root over $\mathbb Q_3$ at an integral parameter is

$$
m\equiv25\pmod{27},\quad 27\pmod{243},\quad
0\ \text{or}\ 1458\pmod{2187},
$$

where the conditions are alternatives. Remove $-964467,-2646,-2,0,25,27,1024$. For each remaining integer take the compositum $B$ of the four marked fields described below. The splitting field of $P_m$ over $B$ has group $(\mathbb Z/3)^2$. It is unramified everywhere and splits at the primes above three. The local claims are given in Lean by their absolute inertia and decomposition implications.

The [rank-two proof and scope](RANK-TWO.md), [unified theorem](BoydCover/EveryChart.lean) and [base-change note](TOWERS.md) give the details. The class group and higher division field consequences are written arguments. The abstract scalar base-change theorem in Lean has explicit representation hypotheses.

## The additional unramified class and composita

The same unramified extensions also exist for $m\equiv729\bmod2187$. This brings the total to **93 residue classes** modulo $2187$, with the same finite exceptions. Complete splitting above three is asserted for the first 92 classes. In particular, for every positive integer $k>5$, $k\ne32$, with $k\equiv0,\pm5\bmod27$, the rank-two unramified extension exists at $m=k^2$. This is a family of density $1/9$ in $k$.

See [the additional inertia proof](INERTIA.md) and [the unified degree-nine and degree-three results](BoydCover/PositiveDensity.lean). The [compositum argument](COMPOSITA.md) gives independent quotients under explicit prime conditions. The formal separation lemma assumes the indicated Galois automorphisms. The construction of these automorphisms by local ramification theory and the class-group conclusions are written arguments.

The same 93 classes are **necessary and sufficient for a root over a strictly Henselian valuation ring's fraction field** in the unramified 3-adic setting. The formal theorem assumes that three generates the maximal ideal, the ring is a Henselian $\mathbb Z_3$-algebra and its residue field is algebraically closed. This gives the exact test over the maximal unramified extension of $\mathbb Q_3$. See [the proof](STRICT.md) and [the valuation-ring theorem](BoydCover/Valued.lean).

## Galois action and twist

For every nonsingular integral parameter the four directions are a single Galois orbit. In the irreducible case the Galois action on the nine roots is **doubly transitive**. At the six regular exceptional integers the factorization is a rational linear factor times an irreducible octic. The [extended proof guide](EXTENSIONS.md) also describes the bijection to the three-division coordinates, the exact discriminant square class on each direction, the map to the ABLR model and the integral Milnor symbol identity. The last two finite-group comparison statements have explicit input hypotheses.

## Cyclic cubic extensions of octic fields

For every integer $m\equiv25\bmod27$ other than $-2,25,1024$, take any root $y$ of $y^4-6y^2+(8-m)y-3$ and either choice of $b^2=(y-1)(y+3)$. The field $\mathbb Q(y,b)$ has degree eight. Adjoining a root of $Z^3-3Z=3/y-1$ gives a cyclic cubic extension unramified everywhere and split at three. See [the proof and written class-group consequence](FIELDS.md), [the precise hypotheses and automorphism statements](BoydCover/FibreFields.lean), and [the explicit coordinate field](BoydCover/MarkedField.lean).

## Further results

* **Sharp rational denominator bound.** A rational parameter $m$ with a rational preimage has reduced denominator $b^3$. Every prime divisor of $b$ is $1$ or $-1$ modulo $9$. The first nonintegral denominator is $17^3=4913$, realized at $x=2$, $m=746496/4913$. With $m=k^2$, the same assertion for the denominator of $k$ is independently sharp at $x=21/4$, $k=19894/4913$. See [the calculation and table](FIBRES.md), [general parameters](BoydCover/WideClass.lean) and [squares](BoydCover/Small.lean).
* **Exact local condition.** For a 3-adic unit $m$, $P_m$ has a root in $\mathbb Q_3$ precisely when $m\equiv25\pmod{27}$. That root is unique. In this class, every integer other than $-2,25,1024$ yields a polynomial irreducible over $\mathbb Q$ with a root over $\mathbb Q_3$. See [local lifting](BoydCover/Local25.lean) and [the combined statement](BoydCover/LocalGlobal.lean).
* **Two classical Thue equations.** All integral solutions of $x^3-3xy^2-y^3=1$ or $3$ are proved within Lean. For right-hand side one, two archimedean logarithms and an integral relative norm equation suffice. See [the descent](THUE.md).
* **Normalized ramification data.** The explicit conditions in [Passport](BoydCover/BelyiCertificate.lean) imply the displayed rational map after changing the source coordinate by $X=-2t$. [The final specialization](BoydCover/Normalized.lean) assumes the normalized data and supplies both Thue lists internally.

## Scope

The algebraic family arose in an investigation of the mod-three regulator associated with Boyd's Mahler measures. [Context and prior work](CONTEXT.md) explains the connection. The polynomial, number-field, finite-geometry and local theorems here are unconditional. The identification of the regulator torsor and the analytic special-value comparisons lie outside this package. In particular the package makes no claim to derive a divisibility theorem for the Mahler-measure coefficient. No priority claim is made.

## Verification

The package uses Lean 4.33.1 with Mathlib locked in [lake-manifest.json](lake-manifest.json). It has no dependency on the OpenAI period library. The [top module](BoydCover.lean) imports the results and prints their axiom lists. The [verification record](verification.txt) reports the checked outcome.

In a clean checkout with Elan and Git, run

```sh
lake exe cache get
lake build BoydCover
lake env lean -j1 --run Verify.lean BoydCover $(cat theorems.txt)
```

For PowerShell, the last command is

```powershell
$targets = Get-Content -LiteralPath theorems.txt -Encoding UTF8
lake env lean -j1 --run Verify.lean BoydCover @targets
```

[Verify.lean](Verify.lean) traverses the selected proof dependencies, permits only the usual propositional extensionality, choice and quotient axioms, replays all reached declarations in a fresh Lean kernel and compares the selected types and proof terms. The local verification used a shared pinned Mathlib cache and a single-worker Lean compiler in the project's import order. The supplied Lake configuration is for standard reproduction.
