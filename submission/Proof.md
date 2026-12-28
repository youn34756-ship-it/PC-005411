# Finite realization in the normalized Ingleton section

Revised solution of [PC-5411](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411). All entropies are in bits. Arbitrary scaling of an exact entropy vector is never used to produce a finite realization.

## 1. Statement

Let $E$ be the entropy tables of four finite-valued random variables, in order $I,J,K,L$. Use exactly the normalized section $S_{ij}$ of the question. The four triples and the total have entropy one. The conditional independence of the outputs given the inputs implies $H(I,J)=1$. Independence and exchange symmetry then give $H(I)=H(J)=1/2$. With $x=h(k),y=h(kl),z=h(ik)$ put $X=(x,y,z)$. The required coordinate table, in mask order with $I$ the low bit, is

$$
 H_X=(0,1/2,1/2,1,x,z,z,1,x,z,z,1,y,1,1,1).
$$

The remaining linear inequality is $s(X)=4z-3-2x+y\le0$. The closure constraint is automatic once there is a finite realization. On the left of the equivalences below we keep that constraint.

**Main theorem.** [Spectrum.Sheets.pc5411_result](PC5411.lean) combines the equivalences below with the strict bound, the top face and the two opposing boxes stated here. For a direct comparison, in the coordinates $(r,g,k)=(1-y,(3+2x-y-4z)/2,2z-3/2)$ put $G_*=G(1/256)>0$ with $G$ defined in §5. Every point of the following two full-dimensional boxes belongs to the prescribed section.

| Box in $(r,g,k)$ | Single finite law in bits |
|---|---|
| $[1/64,1/32]\times [0,G_*]\times [0,1/8]$ | Yes, at most 16384 sample rows |
| $[32/125,97/256]\times [0,G_*/4]\times [0,1/32]$ | No |

The change of coordinates is invertible, so positive volume holds in the original three coordinates too. Every realized point has $y>93/125$, and the entire allowed segment at $y=1$ is realized. These assertions give direct decisions on specified regions without using the general description.

**Exact characterization.** For the table above the following three statements are equivalent.

1. $H_X\in S_{ij}\cap E$.
2. $s(X)\le0$ and at least one finite description from §2 passes at $X$. The description contains integers, finite colorings and finite expressions over rational literals. Its only real inputs are $x,y,z$.
3. $X$ belongs to one of the countably many images in §4. Each map has domain an open rational cube of dimension 0, 1, 2 or 3. It is analytic there and has a linear left inverse with rational coefficients. The grid and both support masks are fixed on that cube. The probabilities vary analytically, with a common bound on the size of the realizing sample space.

For an arbitrary input table one must also check the normalization, symmetries, empty entry and independence equalities. The formal entry points [pc5411_pointwise and pc5411](OriginalSection.lean) use finite alphabets that can differ among the four variables. The auxiliary [sameLaws](OriginalSection.lean) tags their values by the variable and relabels ranges. Conversely, a common finite table is already a family of four finite-valued variables. The empty coordinate vanishes on the closure by continuity. [sameBody](OriginalSection.lean) checks the conditional information expressions against the exact section.

The second description gives a necessary and sufficient condition with a countable existential quantifier and exact real operations. The third gives a geometric description independent of a proposed input point. In particular, apart from at most countably many points, every realized point lies on a nonconstant injective analytic arc of realized points with a common finite grid. The dimension-zero images need not be isolated in the whole union. There is no assertion that any are necessary.

## 2. A countable family of expressions

Fix a positive integer $n$, two nonempty subsets of the row and column indices $0,\ldots,n-1$ and two colorings of the square by $n$ colors each. On the active rectangle each joint color must occur at most once in each row and column. This is a finite combinatorial check. Zero padding is allowed.

A description has $2n$ finite expressions, one for each row weight and then each column weight. Start with the list $[x,y,z]$. Evaluate the expressions in **reverse** order, prepending each result to the list before the next expression. Read the first $2n$ results in their resulting order. A weight outside its mask is replaced by zero. Every active weight must be strictly positive.

Expressions may use rational literals, numbered list entries starting at zero, addition, subtraction, multiplication and natural logarithm. Also allow the following operations on expressions. Here $f(t)$ means evaluation with $t$ prepended to the prior list.

* Substitution evaluates $f(g)$ by prepending the value of $g$.
* Differentiation at the first list entry $u$ uses the upper limit of the forward differences of the expression with that entry replaced by $u+1/(j+1)$ and $u$, with step $1/(j+1)$. On analytic germs it is the usual derivative.
* For rationals $l,r$, the cut of $f$ is
$$
 \sup\{q\in\mathbb Q:l\le q\le r,\ f(l)f(q)>0\}.
$$
On a continuous strictly monotone branch with an interior zero, this selects the unique zero by density of the rationals. Both orientations work.

Use the total real operations of [FiniteRecipe](FiniteRecipe.lean) and [RationalCut](RationalCut.lean), including zero for a missing list entry, real log zero equal to zero and real log of a negative argument equal to the log of its absolute value. The upper limit is taken in the conditionally complete real line as the infimum of eventual upper bounds. Empty or unbounded-above real suprema, and dually infima with no finite lower bound or over the empty set, have the Lean convention zero. The successful selections constructed below use only local analytic derivatives and bracketed simple roots. Arbitrary other descriptions cannot cause false positives because their final weights are tested directly. No witness for an unspecified real parameter may be supplied as a literal.

Let $a_i,b_j$ be the resulting masked weights. Give cell $(i,j)$ mass $a_i b_j$, and label it by row, column and the two colors. For each subset $U$ of labels write $m_U(w)$ for the total mass of cells agreeing with cell $w$ on $U$. Form the **single** residual

$$
 D(X,a,b)=
 (\sum a_i-1)^2+(\sum b_j-1)^2+
 \sum_{U\subseteq\{I,J,K,L\}}
 \left(-\sum_{w\ {\rm active}} a_{i(w)} b_{j(w)}\ln m_U(w)-H_X(U)\ln2\right)^2.
$$

Pass precisely when the matching and positivity checks hold and $D=0$. This implies all the required equalities simultaneously. The product law on at most $n^2$ cells realizes the table. The argument is [errZero and rawGrid](GridCheck.lean) and [lawSize](PatchLaws.lean).

## 3. Why finite expressions suffice

A finite realization has independent inputs. The outputs together are determined by the inputs since the inputs already have full entropy. Each input together with the two outputs recovers the other input by the triple equalities. Hence the support is a product rectangle with just the coloring rule in §2. These implications, including zero masses, are proved in [MatchingLaw](MatchingLaw.lean) and [ColoredGrid](ColoredGrid.lean). A finite sample space of size $n$ suffices as a common index range. Choose the two positive support masks. The weights so far are arbitrary reals.

**Elimination lemma.** Suppose a finite expression in parameters $X$ and $m$ additional real entries $w$ is analytic near $(X_0,w_0)$ and is zero there. In any prescribed neighborhood of this pair, there are replacement entries produced by $m$ expressions from the parameters alone. They are analytic functions near $X_0$, and at $X_0$ the original expression on the replacements is exactly zero. It need not vanish for nearby parameters.

Here are details of the induction, important at singular solutions.

* Omit the first unknown from the list, regarding it as a scalar $t$ over the remaining parameters $u$. Restrict the expression $F(u,t)$ to $u=u_0$. If its germ vanishes identically near $t_0$, a sufficiently close rational constant works. Shrink the neighborhood also to preserve analyticity of the original expression there.
* Otherwise the vertical zero has finite order $d\ge1$. The $(d-1)$st vertical derivative has a simple zero there. The derivative operations agree with the analytic derivatives on a neighborhood, by induction on the order. Apply the analytic inverse function theorem to $(u,t)\mapsto (u,\partial_t^{d-1}F(u,t))$. The triangular differential is invertible. This gives a local analytic root $g(u)$ with $g(u_0)=t_0$. Continuity of the next derivative gives a fixed rational bracket with strict monotonicity for all sufficiently close $u$. The cut expression for this bracket therefore agrees with $g$ on that neighborhood.
* Substitute the selected expression into **the original $F$**, even when selection used a derivative. Apply induction on the remaining entries to this new residual. The substituted expression is analytic and has a zero at the original remaining entries. Continuity allows the neighborhood for induction to be chosen so that the assembled vector stays in the requested neighborhood and the selected expression is still analytic. At zero unknowns there is nothing to do.

See [Branch](Branch.lean), [RootChart](RootChart.lean), [ScalarStep](ScalarStep.lean) and [Eliminate](Eliminate.lean). This does not infer a root of $F$ from a root of its derivative. It retains the original equation throughout.

On the open set of strictly positive active weights all block masses that occur in $D$ are positive, since each includes the cell itself. Zero rows and columns are masked identically, also under perturbation. Thus $D$ has the requisite expression and analyticity by [Residual](Residual.lean). Use the lemma with positivity as the neighborhood condition. The combinatorial grid remains unchanged, the residual is exactly zero and the weights are analytic near the point. This proves necessity in §2. [DiscreteSection](DiscreteSection.lean) combines the two implications. In particular, the proof does not take the original unknown real weights as the description.

## 4. Analytic images in three coordinates

For each finite description $T$ set $W_T(X)$ equal to its weight vector and put $D_T(X)=D(X,W_T(X))$. Use each of the two scalar functions

$$
 f=D_T,\qquad f=D_T+s^2.
$$

To construct a countable collection of maps for a scalar function $f$ of $m$ variables include the identity. For $m>0$, choose a rational vector $v$ with first component nonzero and write

$$
 R_v(u,t)=(0,u)+tv,\qquad
 t=X_0/v_0,\qquad u_i=X_{i+1}-t v_{i+1}
$$

where subscripts in this display are zero-based components. For each nonnegative derivative order and each rational bracket apply the cut to that vertical derivative of $f(R_v(u,t))$ in $t$. Write $t=g(u)$ for the result. Recurse on the function $u\mapsto f(R_v(u,g(u)))$ in $m-1$ variables and lift every resulting map by $u\mapsto R_v(u,g(u))$. The recursion ends at dimension zero. The left inverse on each image is the composition of the displayed linear projections. Rational linearity follows from the explicit formula for [down](Projection.lean) and finite composition, starting with the identity. In Lean the certificate checks the left inverse identity. It has no separate rational-linearity field. Even if the first component of a candidate direction is zero, total division by zero in Lean makes that component of the projection formula zero. In the formal family even choices with $v_0=0$ may be considered, but certification requires the left inverse identity and completeness uses only nonzero first components.

For each resulting map $P$ restrict its domain to an open sup-norm ball $B$ with rational center and positive rational radius. Retain the following pieces, as in [certified](AnalyticAtlas.lean).

* The dimension is at most three, the stated projection is a left inverse, and the color matching rule holds.
* $P$ is analytic throughout $B$, the weight function is analytic at each $P(t)$ and the active weights there are strictly positive.
* At every rational parameter tuple in $B$, $D_T(P(t))=0$ and $s(P(t))\le0$.

Empty balls are immaterial. There are countably many possible images before the filters and therefore also afterwards. Analyticity on the live domain gives continuity, so density extends both tests to all of the cube. This proves soundness.

**Local covering argument.** At a realized point use §3 to get $T$ analytic there with live weights. If the score is strictly negative, take the first function and work inside the open negative set. At equality take the second function. Its zeros require both summands to vanish. In either case $f$ is analytic near the point.

Consider any zero $X$ of a germ of an analytic function of $m$ variables obtained at a recursive step. If the function vanishes on a neighborhood, the identity covers the point locally. This includes dimension zero. Otherwise there is a nearby nonzero value, within a ball of analyticity. By openness and density choose a rational displacement $v$, with all components nonzero, to such a value. The segment stays in the ball. By analytic uniqueness on the segment the restriction in direction $v$ cannot vanish identically near $X$. See [direction](Directions.lean).

The zero in the $t$ coordinate thus has finite order. Taking the derivative of order one less and using a rational bracket as in §3 gives a branch passing **through the chosen point**. No rational replacement of this point takes place. Apply the argument recursively to the restriction of the original function along the branch. This reduces dimension at every nonflat step. Composition yields a local analytic map through $X$ on whose neighborhood the original function vanishes. Shrink to a rational cube retaining the point, analyticity and all open conditions. This proves coverage. See [dropDim](DropDimension.lean), [localPatch](PatchFamily.lean), [localSection](NeighborhoodTest.lean) and [certificateExists](AnalyticAtlas.lean).

This construction proves the geometric equivalence of §1. Its linear projections recover the chart parameters from a candidate point. In positive dimension a small straight line through the parameter lifts to an injective analytic arc by the left inverse, and the product law on the fixed grid varies analytically with it. The images of zero-dimensional pieces form at most a countable set. [PatchLaws](PatchLaws.lean) proves the size bound, the arc statement and countability of its exceptional set.

## 5. Explicit regions with no search for descriptions

For the specific geometry put $r=1-y$, $g=(3+2x-y-4z)/2$ and $k=2z-3/2$. Then $X=((1-r)/2+k+g,1-r,3/4+k/2)$. The letter $k$ in this chart is a scalar. The following independent results give decisions without using the general countable family. Full details of the heavy-atom estimate, the double Markov argument, the binary constructions and scaling in the closure are in [Segments §§3–5](Segments.md).

* Exclude $y\le93/125$. The section contains $((1+t)/4,(1+t)/2,3/4)$ for $0\le t\le1$. The exclusion removes at least $0\le t\le61/125$ on that segment.
* At $y=1$ exactly $1/2\le x\le1$, $z=(1+x)/2$ is realized. There is a construction on 64 rows. On $r+2g+k=1/2$ a realized point must have $g=0$.
* The box $1/64\le r\le1/32$, $0\le g\le G(1/256)$, $0\le k\le1/8$ is realized. A second box below extends the range in $r$ while using narrower bounds on $g,k$.

Let $B$ be binary entropy in bits and define
$$
 A(u)=4u(1-u),\quad L(v)=4B(v)-2B(2v(1-v)),\quad
 G(u)=B(u^2)+B(u(2-u))-2B(u)+2u(1-u).
$$
For **every** $u,v\in[0,1/2]$, all points satisfying
$$
 A(u)\le r\le L(v),\qquad 0\le g\le G(u),\qquad
 0\le k\le 1/2-2B(u)-2B(v)
$$
are realized on 16384 rows. Indeed choose $p\in[0,u]$ by continuity with $G(p)=g$. Then $0\le A(p)\le A(u)\le r$. By continuity choose $q\in[0,v]$ with $L(q)=r-A(p)$. The input budgets fit by monotonicity of binary entropy. Apply the two independent blocks and six extra bits in [Segments §4](Segments.md). No monotonicity of $G,L$ is needed.

In particular $u=1/512,v=1/32$ give the new box
$$
 [1/128,31/256]\times[0,G(1/512)]\times[0,5/256].
$$
Here $A(u)\le1/128$, $L(v)\ge A(v)=31/256$, and $B(u)\le11/512$, $B(v)\le7/32$. The gain is positive because AND and OR are dependent for nondegenerate inputs. See [AdditionalRegion](AdditionalRegion.lean). No optimality is asserted.

### A three-dimensional box of missing points

Write $P(r,g,k)$ for the entropy table in these coordinates. The scaled XOR endpoint $A=P(1/2,0,0)$ in [Segments §5](Segments.md) has $4A$ realized by a single finite law. For
$
 32/125\le r\le97/256,\qquad 0\le g\le G(1/256)/4,\qquad 0\le k\le 1/32
$
choose $t=(1/2-r)\,64/31$. Then $1/4\le t\le 1$, so $Q=P(1/64,g/t,k/t)$ belongs to the first realized box. The affine coordinate change gives
$
 P(r,g,k)=\frac{1-t}{4}(4A)+tQ.
$
The two coefficients on the right are nonnegative. Dilution with a shared activity flag and independent products, as proved in [coneAdd](EntropyCone.lean), place the combination in the closure. It satisfies the section equalities and $s=-2g\le0$. Yet $y=1-r\le93/125$, which contradicts the strict bound for any finite realization. This includes both limiting faces of the stated box. See [interpolateXor and missingBox](MissingVolume.lean).

## 6. Scope

The pointwise theorem has countably many finite syntactic descriptions with real operations including limits and exact comparisons. It gives neither a uniform bound on grid size nor a terminating membership algorithm. The geometric theorem has a countable family of analytic images, with potentially non-effective filters including analyticity on a cube and identities on rational points. It does not establish computable enumeration of the certified subfamily, a finite stratification, a boundary optimum or a finite list of inequalities. The identity and constant charts are covered by the same proof. No density argument with a changing alphabet is used for exact realization.

The problem package fixes the units in the question arising from [Matúš and Csirmaz, Entropy region and convolution, discussion after Theorem 5](https://arxiv.org/abs/1310.5957). See also [Studený, Conditional independence structures over four discrete random variables revisited, Lemma 8](https://arxiv.org/abs/2012.04092) for the double Markov principle related to §5. The formal proof uses Mathlib's analytic inverse and uniqueness theorems and proves the elimination and covering steps above. There is no claim of literature priority.
