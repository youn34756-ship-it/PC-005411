# Exact entropy coordinates at fixed scale

## 1. Result

For [PC-5411](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411) I give an arithmetic characterization by explicit rational polynomials in three coordinates. It is countably infinite. There is also a geometric exclusion and an entire boundary segment with elementary descriptions.

Use the symmetries and normalization of the question. Write
$$
 x=h(k),\qquad y=h(kl),\qquad z=h(ik).
$$
Then $h(ij)=1$ follows from $I(k;l|ij)=0$, and $h(i)=h(j)=1/2$ by independence and symmetry. Thus these three coordinates determine everything. Ingleton in the specified direction reads $4z-3-2x+y\le0$.

**Theorem.** Within the specified body, the points realized by one finite distribution in bits are exactly
$$
 \boxed{\displaystyle
 \bigcup_{m=2}^\infty\ \bigcap_{s=1}^\infty
 \{(x,y,z): 2\cdot 8^{2m}s^{4m}P_{m,s}(x,y,z)\ge1\}.}
$$
Here §2 gives a finite rational recipe for each polynomial of degree at most $2s$. The first successful $m$ is exactly the smallest possible maximum of the two input alphabet sizes. No feasibility test on unknown probabilities or entropy vectors occurs in the recipe. For fixed $m$ a nonmember fails every sufficiently late test. This is an exact set description, with no finite stopping guarantee for general membership.

In addition,

* every realized point satisfies $y>37/50$,
* at $y=1$ the exact answer is the whole segment $1/2\le x\le1,\ z=(1+x)/2$.

Section 5 exhibits a segment of almost-entropic points truncated by the first assertion. These distinctions use the fixed bit scale. The cross-section question appears in [Matúš and Csirmaz, Entropy region and convolution](https://arxiv.org/abs/1310.5957), after Theorem 5.

## 2. Rational polynomials

Use an $m$ by $m$ array of cells. Enumerate ordered pairs of **set partitions** of its cells, called $K,L$. Keep a diagram precisely when every intersection of a $K$ block with an $L$ block is a partial matching, containing at most one cell in each row and column. Denote the row and column partitions by $I,J$. Juxtaposition denotes common refinement.

Use formal indeterminates $a_1,\ldots,a_m,b_1,\ldots,b_m$. For a block $B$ put $p_B=\sum_{(i,j)\in B}a_i b_j$. Form
$$
 f_s(u)=u\sum_{r=1}^s\frac{(1-u)^r}{r},
 \qquad c_s=\sum_{r=1}^s\frac{2^{-r}}r,
 \qquad A_s(D)=\sum_{B\in D}f_s(p_B).
$$
Use the ordered lists
$$
 \mathcal D=(I,J,K,L,IK,IL,JK,JL,KL),\qquad
 v=(1/2,1/2,x,x,z,z,z,z,y).
$$
Set $M=m^2+1$ and
$$
 W=1-\frac{\sum_{d=1}^9(A_s(\mathcal D_d)-c_s v_d)^2}{144 M^2}.
$$
Sum $W^s$ over the retained diagrams. Expand in the formal indeterminates and replace each monomial $a^\alpha b^\beta$ linearly by
$$
 \frac{(m-1)!\prod_i\alpha_i!}{(m-1+\sum_i\alpha_i)!}
 \frac{(m-1)!\prod_j\beta_j!}{(m-1+\sum_j\beta_j)!}.
$$
The result is $P_{m,s}$. Thus the coefficients require only partitions, factorials and rational operations. See [check.py](check.py) for direct evaluation. Complexity grows very rapidly.

## 3. Equivalence

**Why matchings suffice.** In any realization the first two variables are independent and determine the other two jointly. Indeed $h(ij)=h(ijkl)$. On positive supports their product law fills a rectangle and the outputs induce the two partitions. From $h(ikl)=h(jkl)=1$ each joint output is injective along each row and each column. Pad by unused rows and columns to size $m$ and give each new cell fresh singleton blocks in both partitions. Conversely, for any retained diagram and two simplex vectors, independent row and column draws with their two block labels give the required deterministic relations, even on the boundary of the simplices. Matching the nine entropies to $v$ then matches every coordinate, since all triples recover the cell. Let $E_m$ be this fixed-size realizability condition.

**Interpretation of the moments.** Evaluate the indeterminates on the product of two closed probability simplices, with independent uniform probability measures. The monomial rule is precisely integration against these measures, by successive one-dimensional beta integrals (the integral of $u^i(1-u)^j$ on $[0,1]$ is $i!j!/(i+j+1)!$). Thus $P_{m,s}$ is the sum of the integrals of $W^s$.

For $0\le u\le1$,
$$
 0\le -u\ln u-f_s(u)\le1/s,\qquad 0\le \ln 2-c_s\le 1/s.
$$
The first follows at positive $u$ by replacing all tail denominators by $s$ and summing the geometric series. At zero both sides being compared vanish. The second follows from the same series at $1/2$. Moreover $|f'_s|\le 2s$ by differentiation termwise. In particular each error $A_s-c_s v_d$ is bounded in absolute value by $M$ since $0\le v_d\le1$, there are at most $m^2$ atoms and $-u\ln u\le1$. Hence $0\le W\le1$.


**If $E_m$ holds**, fix a witnessing diagram and simplex vectors. Contract both simplices toward their respective witnesses with ratio $\rho=1/(8s^2)$, keeping a set of normalized volume $\rho^{2(m-1)}$. Each input law changes by at most $2\rho$ in $\ell^1$, hence the product and each pushforward by at most $4\rho$. The change of $A_s$ is bounded by $8s\rho=1/s$. At the witness itself the truncations cost at most $M/s$ in each discrepancy. Therefore on this entire set the absolute discrepancies are at most $2M/s$, giving $1-W\le1/(4s^2)$. Bernoulli's inequality gives $W^s\ge1/2$. The integral from this diagram alone is at least $\rho^{2m}/2$. This proves the required test for every $s$.

**If $E_m$ fails**, in every diagram the limiting sum of squared discrepancies (using natural entropies and $(\ln 2)v$) is continuous and strictly positive on a compact set. There are finitely many diagrams, so the minimum over them is positive. The convergence of the truncated discrepancies is uniform by the displayed estimates. Consequently for all sufficiently large $s$, everywhere $W\le r$ for a fixed $0\le r<1$. Hence $P_{m,s}\le B r^s$ with $B$ the diagram count. Multiplying by the prescribed polynomial in $s$ gives a sequence tending to zero. This proves the converse.

Taking the union over $m$ proves the theorem. The order of quantifiers is essential. The proof uses a positive gap only **after** fixing the alphabet bound.

## 4. A forbidden region from the fixed bit scale

Write $Y=(K,L)$ for the output and $b(u)$ for binary entropy in bits. Each input has entropy $1/2$. By the min-entropy bound each has a unique atom of mass above $1/2$. Write their masses as $1-a,1-d$. Then $b(a),b(d)\le1/2$, so $0<a,d<1/9$ because $b(1/9)>1/2$.

Call the output on the pair of heavy inputs the central value, of probability $1-q$. It is the unique majority value. Set $t=a+d$ and $g(t)=t-t^2/2$. The two events with exactly one light input cannot map to this central value by the matching property. Thus
$$
 g(t)\le t-2ad\le q\le t<2/9 .
$$

**Small total light mass.** Decompose the entropy of $Y$ into $b(q)$ and the weighted entropy outside the central value. In that complement condition further on the two heavy/light flags. Conditional entropy can only decrease. On the event that just one input is light its label is determined by $Y$, since the other input is fixed. Independence gives
$$
 y\ge b(q)+(1-d)(1/2-b(a))+(1-a)(1/2-b(d)).
$$
Hence by concavity and monotonicity,
$$
 y\ge B(t):=b(g(t))+(1-\min(t,1/9))(1-2b(t/2)).
$$
On $0<t\le19/100$ this function is nonincreasing. Indeed $0\le b'(g(t))\le b'(t/2)$, $1-t\le1-\min(t,1/9)$ and $1-2b(t/2)\ge0$. Differentiate on either side of $1/9$ and use continuity there. The numerical bound below gives $B(19/100)>37/50$.

**Larger total light mass.** Suppose $t\ge19/100$ and $y\le37/50$. By the triple entropy and conditioning,
$$
 1-y=H(I|K,L)\le H(I|K)=z-x .
$$
Together with Ingleton this implies $x\le(3y-1)/2\le61/100$. Each of $K,L$ has its majority value at the central cell. Since $b(19/125)>61/100$, its total probability away from that value is below $19/125$. Every individual noncentral value of $Y$ differs in at least one coordinate and thus has probability at most $19/125$.

Now $q\ge q_0=g(19/100)=3439/20000$. The distribution
$$
 (1-q_0,\ 19/125,\ q_0-19/125)
$$
majorizes the law of $Y$ after zero padding. The top one and top two partial sums dominate by the preceding bounds and the rest equal one. By Schur concavity its entropy is a lower bound for $y$. That entropy exceeds $37/50$, a contradiction.

The four strict numerical comparisons used here are verified with rational bounds by [check.py](check.py). For completeness they are
$$
 b(1/9)>1/2,\qquad b(19/125)>61/100,
$$
$$
 b(q_0)+\tfrac89(1-2b(19/200))>37/50,\qquad
 H(1-q_0,19/125,q_0-19/125)>37/50.
$$
After removing powers of two, use $\ln v=2\sum_{j\ge0}r^{2j+1}/(2j+1)$, $r=(v-1)/(v+1)$ on $1\le v\le2$. For 24 terms the omitted part is at most $2r^{49}/(49(1-r^2))$.

## 5. A realized segment and a missing part of the body

At $y=1$, Ingleton and $I(i;j|k)\ge0$ force $2z=1+x$. Subadditivity and monotonicity give $1/2\le x\le1$. For any such $x$ take each independent input to consist of three independent bits of respective entropies
$$
 x-1/2,\quad (1-x)/2,\quad (1-x)/2 .
$$
Binary entropy realizes each value by continuity. Output $K$ contains the first two bits of each input, and $L$ the first and third. This gives the stated coordinates and all the required functional dependencies.

For comparison $A=(1/4,1/2,3/4)$ belongs to the almost-entropic body. Start with two independent uniform two-bit strings and use the first and second bits of their bitwise XOR as $K,L$. Divide all entropies by four. This scaling lies in the closure explicitly. Take $n$ independent repetitions with probability $1/(4n)$ and an inactive constant outcome otherwise, including the activity flag at all four labels. Every nonempty joint entropy equals the desired value plus $b(1/(4n))$. The same device scales any fixed finite vector by any nonnegative real factor, and independent products add entropy coordinates. Consequently the segment from $A$ to the realized point $(1/2,1,3/4)$ lies in the body. At fraction $\lambda$ from $A$ its $y$ is $1/2+\lambda/2$. The entire portion $0\le\lambda\le12/25$ fails exact realization. This illustrates why a closure or a free rescaling would change the answer.

