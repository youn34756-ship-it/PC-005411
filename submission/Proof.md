# A rational test for exact finite realization in the Ingleton section

## Result

Let $x=h(k), y=h(kl), z=h(ik)$ for a point of the section in [PC-5411](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411). With indices in order $i,j,k,l$, the 16 entries in subset bitmask order are

$$
(0,1/2,1/2,1,x,z,z,1,x,z,z,1,y,1,1,1).
$$

Indeed $I(k;l|ij)=0$ and the normalized triples give $h(ij)=1$. Independence and symmetry give $h(i)=h(j)=1/2$. All other entries follow by the two symmetries. We use only these equalities, so the test also works without the Ingleton inequality.

For each positive integer $n$ list all tables $X$ of $n$ rows and four columns with entries in $\{0,\ldots,n-1\}$. The answer, restricted to the given section, is

$$
\bigcup_{n\ge1}\ \bigcup_X\ \bigcap_{m\ge1} B(X,m).
$$

Each $B$ is an explicit finite union of rational polyhedra in three coordinates. There are no unknown real probabilities in the test. Every fixed level uses rational arithmetic on rational input. The two unbounded integer quantifiers need not give a terminating decision procedure.

## Constructing a level

Enumerate integer vectors $0\le b_a\le m$ for the rows $a$. Set $p_a=b_a/m$ and $q_a=(b_a+1)/m$. Keep only vectors with $\sum p_a\le1\le\sum q_a$.

For each subset $S$ of columns, partition rows by agreement on $S$. Let $d_S$ count the blocks. For any vector $u$ write $u_A=\sum_{a\in A}u_a$. Define

$$
 F_j(u,v)=u\sum_{r=1}^j\frac{\max(0,1-v)^r}{r},
 \quad B_{S,j}(p,q)=\sum_{A}F_j(p_A,q_A),
$$
$$
 c_j=\sum_{r=1}^j 2^{-r}/r,\qquad
 e_{S,j}=(d_S+2|h(S)|)/j.
$$

Include the point in $B(X,m)$ precisely when some retained vector satisfies, simultaneously for every $S$ and $1\le j\le m$,

$$
 B_{S,j}(p,q)-e_{S,j}\le c_jh(S)\le B_{S,j}(q,p)+e_{S,j}.
$$

Splitting the signs of the three coordinates gives the polyhedral description. On the stated section they are nonnegative. See [grid.py](grid.py) for a direct implementation of a single level.

## Necessity

Any joint distribution on finite alphabets can be written as a table of its support atoms with their weights. Each column uses at most as many distinct labels as there are rows. Renumbering separately in each column preserves every partition and hence every entropy. Conversely, the columns of any weighted table define four variables on one finite probability space. Zero weights are allowed.

If $w$ realizes $h$, choose $b_a=\lfloor mw_a\rfloor$. The crossed sums bound the diagonal sum from below and above by monotonicity in each argument. For $0\le t\le1$,

$$
 0\le -t\log t-F_j(t,t)\le 1/j.
$$

At zero both expressions vanish. Otherwise expand the logarithm and bound the remainder by $t\sum_{r>j}(1-t)^r/j$. At $t=1/2$, doubling gives $|c_j-\log 2|\le2/j$. Summing the atom estimates and accounting for the base conversion gives the stated error. These are the two bounds checked in [Boxes.lean](Boxes.lean), using [Entropy.lean](Entropy.lean).

## Sufficiency

Fix the same $n,X$ throughout. Pick a witness for each $m$. The lower endpoints lie in the compact unit cube. Along a subsequence they converge to $w$, and the upper endpoints have the same limit since each width is $1/m$. The mass inequalities force $\sum w_a=1$.

Fix any $S,j$. Every sufficiently late test in this subsequence includes this particular inequality. Each finite crossed sum is continuous even at zero. Passing to the limit puts $c_jh(S)$ within $e_{S,j}$ of $B_{S,j}(w,w)$. The two approximation estimates now bound the difference between the true entropy in nats and $h(S)\log 2$ by $2e_{S,j}$. Letting $j$ tend to infinity gives equality. The same weights work simultaneously for all subsets. This proves exact realization by one finite law. Allowing $n$ to grow with $m$ would invalidate the compactness argument.

[Exact.lean](Exact.lean) proves the equivalence on all set functions. [SectionEq.lean](SectionEq.lean) specializes it to three coordinates. The kernel checks both directions without any hypothesis about convergence of a selected family of distributions.

The section is from [Matúš and Csirmaz](https://arxiv.org/abs/1310.5957), following Theorem 5. The test answers the exact membership question with an infinite description. [Supplement.md](Supplement.md) preserves the earlier moment approach and separate geometric estimates for context. They are independent of this theorem and only partially formalized.
