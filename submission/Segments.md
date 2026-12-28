# Single finite laws on the normalized Ingleton section

## 1. Statement and coordinates

We give a parametrization by line segments. Each generator takes two arbitrary probability vectors and two colorings of a square. The input weights need only satisfy simplex constraints and inequalities. A fixed scalar inverse determines an auxiliary parity bit. The output is an interval, possibly empty or a singleton. We also give direct membership rules in specific regions, including a three-dimensional subset strictly below the top face. The general description still uses unbounded finite squares and real parameters.

Write $I,J,K,L$ in the order $i,j,k,l$ of [PC-5411](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411). Entropies are in bits throughout. Let $E$ be the set of entropy vectors of single finite laws. Let $S$ be the subset of its closure specified in the question. Use $x=h(k),\ y=h(kl),\ z=h(ik)$. The total and all triples are 1. Conditional independence of $K,L$ given $I,J$ then forces $h(ij)=1$. Independence and symmetry give two half-bit inputs. Thus the equality constraints, including the value on the empty set, amount to the following table in binary mask order, with $I$ the low bit.

$$
(0,1/2,1/2,1,x,z,z,1,x,z,z,1,y,1,1,1).
$$

Write $P(r,g,k)$ for this table with

$$
 x=(1-r)/2+k+g,\quad y=1-r,\quad z=3/4+k/2.
$$

Here the scalar $k$ is a coordinate, distinct from the label of $K$. Inversely $r=1-y,\ k=2z-3/2,\ g=(3+2x-y-4z)/2$. The Ingleton expression in the question equals $-2g$. For points of $S$ we have

$$
 k\ge0,\quad 0\le 2g\le r,\quad r+2g+k\le1/2.
$$

Indeed $H(K,L\mid I)\le H(K\mid I)+H(L\mid I)$ gives $2z\ge3/2$. Conditioning on $K$ gives $2z\ge1+x$ and $z+y\ge1+x$ by applying subadditivity to $I,J$ and $I,L$ respectively. These inequalities pass to the closure.

**Theorem.** The union in §2 equals $S\cap E$. The following additional rules apply in the indicated order to the table $P(r,g,k)$.

1. For $r\ge32/125$ reject. There are actual points of $S$ in this excluded band, as shown in §5.
2. For $r=0$ accept exactly $g=0,\ 0\le k\le1/2$.
3. For $r+2g+k=1/2$ and $g\ne0$ reject.
4. Put $B(p)=-p\log_2 p-(1-p)\log_2(1-p)$ with the endpoint convention, and set

$$
 G(p)=B(p^2)+B(p(2-p))-2B(p)+2p(1-p),\quad
 a(r)=\min(r/4,1/256),\quad T(r)=1/2-2B(a(r))-2B(r/2).
$$

For $0\le r\le1/32,\ g\le G(a(r)),\ k\le T(r)$ accept exactly $g,k\ge0$. Here $T(0)=1/2$, $T$ is continuous, and for $0<r\le1/32$ we have $G(a(r))>0,\ T(r)\ge1/8$. In particular the entire box

$$
 [1/64,1/32]\times[0,G(1/256)]\times[0,1/8]
$$

is realized, with at most 16384 atoms per law.
5. Else use membership in the union in §2.

The general union applies independently of the shortcuts. There is no assertion of finite termination of the inverse membership problem, an alphabet bound for the whole set, or a list of inequalities in $x,y,z$ alone. The Lean theorem is **Spectrum.pc5411_revised** in [PC5411Revision.lean](PC5411Revision.lean). Its only argument is the candidate set function. See **generateAll** for the independent union formula and **realizedPrism** for the box.

## 2. Generation without a target vector

For any positive integer $n$, choose two vectors of nonnegative weights of length $n$, each summing to one. Give cell $(i,j)$ their product weight. Give each cell an ordered pair of colors, each drawn from $n$ colors. On positive cells each joint color must occur at most once per row and at most once per column. Empty rows, columns and unused colors allow padding.

For the four partitions by row, column, first color and second color, in that order, form the table $v$. For a subset use the common refinement of its partitions and sum $-p\log_2p$ over its block masses. Use $0\log_2 0=0$. Below, $v(IK)$ means an entry of this table. Define

$$
 A=v(I),\quad D=v(J),\qquad R=A+D-v(KL),\qquad
 s_F=v(IF)+v(JF)-A-D-v(F)\quad(F=K,L).
$$

Set

$$
 d=|s_K-s_L|,\qquad b=(R-s_K-s_L)/2.
$$

Discard if $d>1$ or $b<0$. Compute $p$ as the **least** point of $[0,1/2]$ with

$$
 2 B(p)-B(2p(1-p))=d.
$$

This is one fixed univariate inverse independent of the requested vector. The left side is continuous with endpoint values 0 and 1. Hence the level set is compact and nonempty. For $d=0$ the answer is zero.

Add to $v$ the table of two fresh independent Bernoulli $p$ inputs whose parity is sent to the color of smaller $s_F$ (first on ties), with the other output constant. Call the sum $w$. This is just a four-cell table addition. Recompute $A,D$ on $w$, and put $u=w(IK),\ v'=w(IL),\ m=w(JK),\ n'=w(JL)$. Output the closed segment

$$
 \boxed{\quad P(R+d,b,k),\qquad
 \max(m+n'-A-2D,\ u+v'-2A-D)\le k
 \le 1/2-2(A+D-\min(u,v',m,n')) .\quad}
$$

An inverted interval is empty. $R,d,b$ in this display are from the original grid. Only the endpoints use the corrected table. Take the union over all choices above. The coloring constraint is combinatorial. The other filters are inequalities and the parameters need no normalization to half-bit entropies.

### Proof of sufficiency

The input pair determines both colors. Given one input and the colors, the matching property recovers the other input on positive cells. Thus $v(IJ)$, all triples and the total equal $v(I)+v(J)$. These identities also hold for the parity correction and their sum. Tables add by independent products, concatenating the corresponding labels. No division of a realized vector by an arbitrary positive scalar is used.

The correction adds $B(p)$ to each input entropy, $B(2p(1-p))$ to the joint color entropy, and $2B(p)$ to each mixed pair involving parity. A mixed pair with the constant has entropy $B(p)$. Therefore the loss increases by $d$ and precisely the smaller interaction increases by $d$. On $w$ both interactions equal $(R+d)/2-b$.

For a set of labels $U$ carry independent information of entropy $t$ on exactly those labels. This adds $t$ on every subset meeting $U$ and zero elsewhere. Any $t\ge0$ works using finitely many independent bits of entropy $t/M$ with integer $M>t$, by continuity of $B$. Use six independent additions to $w$.

| Labels | Entropy added |
|---|---|
| $IKL$ | $k-(m+n'-A-2D)$ |
| $JKL$ | $k-(u+v'-2A-D)$ |
| $IK$ | $1/4-k/2-(A+D-n')$ |
| $JK$ | $1/4-k/2-(A+D-v')$ |
| $IL$ | $1/4-k/2-(A+D-m)$ |
| $JL$ | $1/4-k/2-(A+D-u)$ |

Nonnegativity is exactly the stated interval. Summing the three additions at $I$ gives $1/2-A$, and at $J$ gives $1/2-D$. Every triple and the input pair meet all six sets. The mixed pair $IK$ misses just $JL$, giving $u+1-A-D-(1/4-k/2-A-D+u)=3/4+k/2$, and likewise for the other three. The joint colors gain $1-A-D$, leaving loss $R+d$. Each addition has zero interaction for both colors. Solving for each output entropy gives $(1-R-d)/2+k+b$. This proves the entire table and the Ingleton inequality since $b\ge0$. Every output is realized by a single finite product law. See **barMetrics**, **corrected**, **paddingFormula**.

### Proof of necessity

Any finite law can be written on a finite sample space of size $n$, with each label taking at most $n$ values after relabeling its support. The zero mutual information implies product input masses. Equality of the entropy of $IJ$ and of all four labels implies the colors are determined on input cells. Equality for $IKL$ and $JKL$ gives both recovery statements. Thus the actual table is produced by a proper grid. These equality cases follow from strict Gibbs inequality for independence and strict entropy increase on splitting a positive block for recovery. The Lean development proves both, including zero masses.

For this grid $R=r,\ s_K=s_L=2z-1-x$, so $d=0,\ b=g$. The parity table vanishes and both endpoints equal $2z-3/2$. The point is included. This last argument needs singleton intervals, whereas sufficiency also generates extended intervals from grids which individually need not be in the section. See **sectionMatching**, **extractDiagram**, **saturated** and **correctId**.

## 3. A fixed-scale obstruction

Suppose $y\le93/125$. The inequalities $1-y\le z-x$ and $4z-3-2x+y\le0$ imply $x\le(3y-1)/2\le77/125$. We will contradict $y\le93/125$ using the grid structure. Denote the joint color by $Y$.

Each half-bit input has an atom of mass greater than $1/2$, since otherwise all positive surprisals are at least one bit. Write the two heavy masses as $1-a,1-d$. Here $d$ denotes a light mass locally. We have $0<a,d<1/9$ by grouping the complement, strict increase of binary entropy up to $1/2$ and $B(1/9)>1/2$. Let $c$ be the color pair in the heavy-heavy cell. No cell with exactly one heavy input has this color pair.

**Small total light mass.** Suppose $a+d\le19/100$. Supplement $Y$ with a marker. If the row is heavy send the first flag. Otherwise if the column is heavy send the second flag. Otherwise send the light row index. This decodes the cell by the matching property. Given $Y$, assign probability $80/81$ to the flag branch and $1/81$ to sending a light row with probabilities proportional to the light row masses. At $Y=c$ put all flag weight on the first flag, and elsewhere split it equally.

By Gibbs inequality the extra expected log loss bounds $1-y$ from above. Explicitly the bound in bits is

$$
 \log_2(81/80)+(a+d-2ad)+ad\log_2 80+d(1/2-B(a)).
$$

The flag split is charged only for exactly one light input. Both light inputs occur with probability $ad$, and the light-row conditional entropy is $(1/2-B(a))/a$. The probability model gives positive mass to every event that occurs. Formally Gibbs follows from $u\ln(u/v)+v-u\ge0$, strict for unequal masses, with the zero cases by direct evaluation.

Average this bound with its row-column reversal. Concavity gives $B(a)\ge(9/2)a$ on this interval and likewise for $d$. Since $80^2<2^{13}$ and $81^{55}<2\cdot80^{55}$, the terms in $ad$ have nonpositive sum. The bound is strictly below

$$
 1/55+(5/4)(19/100)<32/125,
$$

a contradiction. See **codeInequality** and **smallLight**.

**Large total light mass.** Suppose $t=a+d\ge19/100$. The probability $q$ of $Y\ne c$ satisfies

$$
 3439/20000\le t-t^2/2\le t-2ad\le q\le t\le2/9.
$$

The first bound uses monotonicity on this interval. Each color separately has its central value with probability at least $1-q>1/2$. Since its entropy is at most $77/125<B(153/1000)$, its complement has mass at most $153/1000$. Every other joint value differs in some color, so has mass at most this cap.

If every off-center atom has mass at most $379/20000<1/32$, its contribution per unit mass is at least five bits, giving $y\ge5q>93/125$. Otherwise isolate one of mass $u\in[379/20000,153/1000]$. Grouping yields

$$
 y\ge H(1-q,u,q-u)\ge H(16561/20000,153/1000,379/20000)>93/125 .
$$

For the middle inequality, first redistribute the last two masses of the right-hand triple to $u,3439/20000-u$, each between the two original values. Then move $q-3439/20000$ from the first to the third. Both steps increase entropy weakly by concavity, since the redistributed pair stays between its two original endpoints. See **cappedTail** and **excludedBand**.

For all strict numerical comparisons use $-\log_2(a/b)>m/n$ when $a^n2^m<b^n$. The lower bounds on the surprisals of $1/9,8/9,153/1000,847/1000,16561/20000,379/20000$ are respectively $19/6,1/6,46/17,11/46,16/59,17/3$. Multiply by the masses and add. [LogCertificates.lean](LogCertificates.lean) proves the comparisons by integers.

## 4. Direct constructions and the equality constraint

**Top and taper.** When $r=0$ the necessary inequalities already force $g=0$ and $0\le k\le1/2$. Taking the trivial grid in §2 yields the whole segment. Equivalently at each input use a common bit of entropy $k$ seen by both outputs and two exclusive bits of entropy $(1/2-k)/2$ each seen by one output. All six are independent, giving a sample space of size 64.

For the taper, take two independent copies of a pair of independent Bernoulli $p$ inputs. In one copy output AND and OR. In the other swap the outputs. Concatenate corresponding labels. The pair of outputs in one copy has entropy $2B(p)-2p(1-p)$ since just the two equiprobable mixed states merge. Given an input, one output is constant and the other carries the remaining input, with their roles depending on the given value. The four mixed pair entropies after concatenation therefore all equal $3B(p)$. The quantity $G(p)$ in §1 is the mutual information of AND and OR in one copy. It is strictly positive for $0<p<1$, since AND true and OR false are incompatible events of positive marginal probability.

Write a block's five entries as input entropy, output entropy, joint output entropy, mixed pair entropy and total. All triples and the input pair have the total entropy. The double copy has entries

$$
 (u,u-R/2+G(p),2u-R,3u/2,2u),\qquad u=2B(p),\quad R=4p(1-p).
$$

A second double copy with parameter $q$, using parity and a constant then swapping, has the same formulas with $u'=2B(q)$, gain zero and loss $R'=4B(q)-2B(2q(1-q))$. Since parity is a function of AND and OR, $R'\ge4q(1-q)$.

Choose $0\le p\le a(r)$ with $G(p)=g$ by continuity starting at zero. Then $R\le r$. As $q$ goes from zero to $r/2$, its loss starts at zero and ends at least $2r(1-r/2)\ge r$. Choose $q$ by continuity to make $R'=r-R$. The remaining input budget $t=1/2-u-u'$ is at least $T(r)$. Use the six bits of the top construction with entropies $k$ and $(t-k)/2$ per exclusive bit. Adding gives exactly $P(r,g,k)$ on $16\cdot16\cdot64$ rows. For the uniform budget bound use
$B(2^{-n})\le(n+2)2^{-n}$, from $-(1-p)\ln(1-p)\le p$ and $\ln 2\ge1/2$. Apply this with $n=8,6$. The width follows from strict positivity of $G$ and the definition of $a$. See **blockFamily**, **taperWidth** and **taper**.

**Equality constraint.** If $r+2g+k=1/2$ then $z+y=1+x$. For each $X=I,J$ this means
$I(X;K\mid L)=I(X;L\mid K)=0$.
On support the posterior of $X$ given $(K,L)$ is thus separately a function of $K$ and of $L$, by the Gibbs equality case applied to $P(X,K)P(L,K)/P(K)$ and its reversal. Take $W$ to be the pair of these two posterior vectors. It has finite range. Conditioning on $W$ gives the same posterior for each input as conditioning on $K,L$ by averaging within a fiber. Hence $H(X,W)=1-y+H(W)$. Conditional subadditivity first for $I,J$ and then for $K,L$ gives

$$
 1+H(W)\le2(1-y+H(W)),\qquad y+H(W)\le2x.
$$

Thus $3y\le1+2x$. Substitution of $z=1+x-y$ gives $4z-3-2x+y\ge0$. The opposite inequality holds in the section, forcing $g=0$. The proof in **statisticBound** needs only the upper bound on $H(X,W)$. This is an application of the double Markov principle. We do not claim that the condition alone is sufficient or that a strictly violating almost-entropic point must exist on this particular plane.

## 5. Why the exclusion removes actual points of the section

For $0\le t\le1$ take

$$
 (x,y,z)=((1+t)/4,(1+t)/2,3/4).
$$

The endpoint at $t=1$ is on the top segment. For $t=0$ use two independent copies of a fair pair of bits, sending parity to one output and a constant to the other and reversing the roles in the second copy. The resulting table is four times the endpoint. To place the interpolated points in the closure one must justify scaling. For a finite entropy table $v$ and $s\ge0$ take $N$ independent copies and reveal them when a single independent flag of probability $s/N$ is on, for positive integers $N\ge s$. Each label includes the flag. The resulting entropy on a nonempty subset $U$ equals $B(s/N)+s v(U)$ and tends to $s v(U)$. Apply this separately with coefficients $(1-t)/4$ and $t$ to the two finite tables, and add by independent products. The limit satisfies the section constraints including $g=0$. For $0\le t\le61/125$ the exclusion in §3 forbids every single finite law. See **coneAdd**, **sectionLineMem**, **missingSegment**.

## 6. Scope and sources

The problem is the fixed-bit version of the section question in [Matúš and Csirmaz, Entropy region and convolution](https://arxiv.org/abs/1310.5957). [Studený, Conditional independence structures over four discrete random variables revisited](https://arxiv.org/abs/2012.04092) studies conditional Ingleton inequalities and gives the double Markov property in Lemma 8. Our equality argument uses posterior vectors and proves the required implication internally. The quantitative exclusion uses the half-bit scale, and the generators preserve exact units. No assertion about a published optimum or about the accuracy of other literature summaries in the problem package is needed.

This replaces the earlier general approximation criterion. The nontrivial positive and negative regions, the membership of the missing segment in the closure and the forward segment parametrization are all included in the Lean development. Whether a parametrization with unrestricted finite size and continuous weights meets the intended standard of geometric characterization is a question for expert review.
