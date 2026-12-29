# Sharp unramified local root test

There are three different arithmetic assertions about the extra class in [the inertia proof](INERTIA.md).

* The polynomial need not have any root in $\mathbb Q_3$.
* The polynomial has a root over a specified extension of $\mathbb Q_3$.
* The compositum of the oriented fields admits the indicated unramified extension.

This note gives the exact answer to the second question for the maximal unramified extension. It does not claim a converse to the third assertion.

Let $F$ be a characteristic-zero valued field whose valuation ring $A$ is a Henselian $\mathbb Z_3$-algebra with algebraically closed residue field and maximal ideal $3A$. For any ordinary integer $m$, the theorem in [Valued.lean](BoydCover/Valued.lean) proves

$$
\exists x\in F,\ P_m(x)=0
\quad\Longleftrightarrow\quad
m\equiv25\pmod{27}\ \text{or}\ m\equiv27\pmod{243}\ \text{or}\ 729\mid m.
$$

For squares $m=k^2$ this says precisely $k\equiv0,\pm5\bmod27$. These hypotheses apply to the maximal unramified extension of $\mathbb Q_3$. Its valuation ring is the strict Henselization of $\mathbb Z_3$, with uniformizer three and residue field $\overline{\mathbb F}_3$. See [Temkin, §2.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v186-n1-p03-nodoi.pdf#page=8) for the valued-field terminology. The formal theorem quantifies over the stated valuation rings.

## Necessity

In fact [Necessary.lean](BoydCover/Necessary.lean) works over any integral domain in which three is a prime element, taking the union of the ordinary and reciprocal integral charts. The divisibility of rational integers by powers of three descends to $\mathbb Z$ by cancellation and Bézout.

The reciprocal chart with integral $t$ gives $729\mid m$ since $1+9t-27t^3$ is prime to three. In the direct chart write $x$ for the integral root. If $3\nmid x$, the factor $x^3+9x^2-27$ is prime to three and again $729\mid m$. For $x=3u$ put $D=u^3+3u^2-1$. Then

$$
mD^3=27u^6(3u+2)^2.
$$

For $u\equiv0,1,-1\bmod3$, substitution gives respectively $729\mid m$, $m\equiv25\bmod27$, $m\equiv27\bmod243$ by the integral identities in the [three-adic calculation](RANK-TWO.md). The key issue is that the residue field may be larger than $\mathbb F_3$.

Assume $u$ and $u-1$ are prime to three. Then $D$ is prime to three as well. Write $m=27j$ with $j\in\mathbb Z$ prime to three. The equation gives

$$
jD^3=u^6(3u+2)^2.
$$

Since $j^3\equiv j\bmod3$, we get $3\mid jD-u^2$. Cubing this congruence gains a power of three. Substituting the equation again and cancelling $u^6$ gives

$$
j^2(3u+2)^2\equiv1\pmod9.
$$

Write $j^2=1+3c$ with $c\in\mathbb Z$. On reducing, $3\mid u+1+c$. Thus $u$ reduces to an ordinary integer. It follows that $3\mid u^3-u$, leaving only $u\equiv-1\bmod3$ in this branch. See [ResidueBound.lean](BoydCover/ResidueBound.lean).

## Sufficiency

The [92 classes over the base](BoydCover/LocalList.lean) lift already over $\mathbb Q_3$. It remains to treat $m=729q$ with $q\equiv1\bmod3$. Use the monic polynomial

$$
G(W)=(W^3+9qW^2-27q^3)^3-W^6(W+2q)^2.
$$

We have $729 G(qx)=q^8 P_m(x)$. Its reduction is $W^6(W^3-(W+2)^2)$. A root of the last cubic exists over the residue field and is simple, since it is neither $0$ nor $-2$. Hensel lifting and $q\in A^\times$ produce an integral root of $P_m$. The [ring theorem](BoydCover/UnramifiedTest.lean) only needs a residue root of that cubic for this step.

In particular, over $\mathbb Q_3$ itself the case $m\equiv729\bmod2187$ has no root, whereas an unramified cubic extension suffices. This distinction accounts for the difference between the 92-class and 93-class statements.
