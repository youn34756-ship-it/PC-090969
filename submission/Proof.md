# A single concave cap is strictly suboptimal on the clamped rhombus

**PC-90969**

For $\Omega=\{(x,y): |x|+2|y|<2\}$ the answer is **no**. With zero extension, $V(f)=\int f$, nuclear norm equal to the sum of the absolute eigenvalues, and all perimeter jumps charged, we prove

$$
K=\inf_{f\in C_c^\infty(\Omega),\ V(f)>0}\frac{5\int_\Omega\|D^2f\|_*}{V(f)}
\ <\
C=\inf_{v\ {\rm cap}}\frac{5\sum |e|\,|[\nabla v]\cdot n_e|}{V(v)} .
$$

There is no sign condition in the first infimum and no bound on the number of cells in the second. The proof gives no numerical lower bound on $C-K$. The linked Lean files give the detailed derivations. The two infima appear together in [RhombusResult](RhombusResult.lean).

## 1. A closed chain comparison

Use a conforming polygonal partition with counterclockwise cell boundaries. This convention costs nothing. Split edges at all vertices and crossings. If convex cells are needed, cut by all the supporting lines of the finitely many segments. The two-dimensional regions inside the base are convex, their interiors avoid all original cell boundaries and each affine restriction extends to the closure. The new cuts inside one piece have zero jump. Subdivision adds lengths with the same jump. In [FoldMesh](FoldMesh.lean) incidence is a permutation of the oriented cell sides into opposite pairs and the outer rim. This is the input representation of a partition.

Concavity extends the plane of each cell to an upper support by testing along segments from an interior point. Across an internal edge the two outward gradient fluxes sum to the absolute normal jump times length. At an outer edge the outward flux is negative, since the plane vanishes there and lies above a strictly positive value inside. Each cell has zero total flux by telescoping the rotated edge vectors. Thus internal work equals perimeter work $D$, and the quotient is $10D/V$. This includes edges on the clamp. See [PanelSupport](PanelSupport.lean), [FluxSigns](FluxSigns.lean) and [FluxBalance](FluxBalance.lean).

For an auxiliary problem take a finite closed chain with endpoints in a set $S\subset\overline\Omega$. For each directed edge $ab$ let $N$ be $b-a$ rotated clockwise through a right angle. Require $N\cdot(x-a)\le0$ on $S$ and
$N\cdot(x-a)+w u(x)\le0$ wherever $u>0$, with $w>0$ depending on the edge. Here $u$ is continuous, nonnegative and supported in the closed plate. Write $g=|b-a|/w$, $n=N/|N|$. The chain costs $D=\sum |b-a|g$. For positive volume every edge has positive length.

Let $M$ be the supremum of $V/D$ for positive cost, with zero adjoined. The cap rim qualifies by the support property. Therefore

$$ C\ge 10/M. $$

A four-triangle tent witnesses nonemptiness. For finiteness, sum the support inequalities at a positive point. The sum of the offsets involving that point cancels by closure. Each remaining offset relative to the initial vertex is bounded by edge length times the total length, and Cauchy's inequality bounds the square of total length by $D\sum w$. Even the looser estimate $u\le 2D$ on the enclosing square of area 16 suffices. See [ChainOptimum](ChainOptimum.lean), [CapChain](CapChain.lean) and [TentCap](TentCap.lean).

Reflect the successive vertices $(35,0),(33,6),(28,11),(0,25)$ divided by 25 in both axes. Take the unit pyramid on the resulting polygon. Each edge costs $|b-a|^2/\det(a,b)$, the area is $\sum\det(a,b)/2$ and volume is area divided by three. Thus
$10/M\le1260500/20111<63$. The [rational check](check.py) evaluates the quotient. [PyramidTest](PyramidTest.lean) proves the required strict test $10<63M$ directly.

## 2. Compactness from a single chord

Scale heights to $D=1$ and take $V\to M$ with $V>M/2$. Edges follow the boundary of the convex hull in positive order since they all support it, with a common open positive set to their left. A repeated circuit would split into two closed chains, subdividing an edge proportionally if necessary. Each still supports the whole function and would cost at least $V/M>1/2$. Thus there is one turn. The formal argument derives the order of triples directly from oriented supports and exclusion of subcycles in [ForcedOrder](ForcedOrder.lean) and [RimFromChain](RimFromChain.lean).

Use constant speed $d$ and one turn of parameter length $1/2$, repeated to handle the seam. Write $z'=d(-n_2,n_1)$. Slopes have a uniform positive lower bound since each support bounds the height by $g$ times the plate diameter and $V>M/2$. This bounds the perimeter above. It is bounded away from zero because the positive set lies in the hull, has height at most 2 and has area bounded by the squared perimeter.

On an arc starting at $o$ of length $\ell=dh$ write $E$ for averaging. Put

$$
A=Eg,\quad B=E(1/g),\quad m=En,\quad v=n-\frac{m}{Bg},
\qquad q=E\|v\|_1,\quad F=AB-|m|^2 .
$$

Then $Ev=0$ and $q^2\le2B E(g|v|^2)=2F$. For a short arc replace it by its chord. Its outward vector is $\ell m$, so weight $\ell B$ gives cost $\ell|m|^2/B$ and plane $L(x)=-m\cdot(x-o)/B$. The retained vertices are on the left by triple order. Clip $u$ to $\min(u,\max(0,L))$.

For $b_s=n_s\cdot(z_s-o)\ge0$, we have $Eb_s\le2\ell q$. Indeed integrate $z'$ and use
$|\det(n_s,n_t)|\le\|v_s\|_1+\|v_t\|_1/(Bg_s)$, by expanding one factor and then the other. On $u>0$ averaging supports gives $B(u-L)\le Eb_s$. On the affected set $U$ one also has $v_s\cdot(x-o)\le b_s$ since $L<u$. Its mean in $s$ is zero, hence $E|v_s\cdot(x-o)|\le2Eb_s$. For any $v$, in the enclosing square the strip $|v\cdot(x-o)|\le a$ has area at most $16a/\|v\|_1$ by slicing in the larger component. Taking $a=|U|\|v\|_1/32$ gives a first moment at least $|U|^2\|v\|_1/64$. Consequently $|U|\le256\ell$ if $q>0$. If $q=0$ the volume loss is zero. In either case $B\Delta V\le512\ell^2q$. Comparing with $M$ yields

$$
M\ell F\le512\ell^2 q+B(M-V),\qquad hF\le c(h^3+M-V).
$$

The last step absorbs a square using $q^2\le2F$ and the uniform bounds. See [SweptBound](SweptBound.lean), [CutArea](CutArea.lean), [CutVolume](CutVolume.lean) and [ChordDefect](ChordDefect.lean).

Each component variance of $n$ is at most $1-|m|^2$, and that of $\log g$ is at most $AB-1$ by centering at $\log A$ and applying $x^2\le e^x+e^{-x}-2$. Thus each field has squared oscillation integral at most $c(h^3+M-V)$. The fields are bounded in $L^1$ by the lower slope bound and the cost. Extract convergence of their integrals on a countable sequence of refining grids. Replacing each by cell averages has $L^1$ error with limsup $O(h)$ by Cauchy's inequality. This gives a subsequence converging in $L^1$ and almost everywhere. On the limit each interval has squared oscillation integral $O(h^3)$ by Fatou. The differences of successive endpoint half-interval averages are $O(h)$ at scale $h$. Sum the geometric series at both ends and use differentiation at Lebesgue points to get Lipschitz representatives. See [RimCompact](RimCompact.lean), [ArcDerivative](ArcDerivative.lean) and [RimFields](RimFields.lean).

## 3. An extremal envelope

Pass also to limits of initial points and speeds. Integration gives uniform convergence of the positions, preserving support and triple order. The limit has Lipschitz unit normal $n$ and Lipschitz positive slope $g$. Form the envelope

$$ u(x)=\max(0,\min_s g_s n_s\cdot(z_s-x)). $$

On the plate this dominates the pointwise limsup of the heights by testing every parameter of convergence, then using density and continuity. The body is the intersection of the inward half-planes. The positive mass ensures interior. Its boundary is traced by $z$. For detail, if a point of the body on a supporting line were missed, take it as origin. The normalized projection of $z$ onto the tangent of that line is monotone since the curve stays on one side and the origin lies to the left of each directed tangent. Periodicity makes it constant, forcing collinearity. Every boundary point has an active support by compactness. Triple order and the nonzero tangent exclude a repeated point within a turn, since then one of the two arcs would have to lie on the same support line and return with constant tangent. Convexity puts the body in the plate. See [RimCoverage](RimCoverage.lean), [SimpleRim](SimpleRim.lean) and [ConvexBody](ConvexBody.lean).

The volume is at least $M$ by bounded reverse Fatou, and $d\int_{\rm turn}g\le1$ by Fatou. For any continuous positive slopes on this curve the converse comparison $V\le Md\int_{\rm turn}g$ holds. Use inscribed chords of a fine uniform mesh, each weighted by arc length divided by the slope at the start. The planes converge uniformly on the plate to the corresponding tangent supports, by uniform continuity of the tangent and boundedness of the slopes. Lower the envelope by $\epsilon$ and take the positive part. It now qualifies for this chain, losing at most $16\epsilon$ in mass. Each chord costs at most arc length times its starting slope. Pass to the Riemann integral and let $\epsilon$ decrease to zero. Thus $V(u)=M$ and the cost is one. See [MeshChain](MeshChain.lean), [ExactEnvelope](ExactEnvelope.lean) and [ExtremalCurve](ExtremalCurve.lean).

Slopes at contacts of the same supporting line agree. Indeed the contacts form a flat arc, possibly across the seam, by triple order. If the slope varied, reduce it continuously on an interior subarc where it exceeds a smaller value on that line, leaving the smaller value unchanged. This preserves the envelope and strictly lowers cost. By compactness any minimizing plane at interior points approaching $z_s$ consequently has gradient tending to $-g_s n_s$, uniformly in $s$. See [ContactSlope](ContactSlope.lean) and [BoundaryTrace](BoundaryTrace.lean).

Write $G(s,t)=z_s-t n_s$. Chord distance controls the shorter parameter separation by local nonzero speed and compact injectivity away from the diagonal. Hence the normal is Lipschitz in position, and the departure from the tangent is at most a constant times squared chord distance by integration. For small positive $t$ these estimates give $|G(s,t)-z_j|^2\ge t^2+c|z_s-z_j|^2$ for a uniform $c>0$. The inward points lie inside and have depth $t$, the minimum supporting distance. This also follows from the normal foot construction in [NormalFoot](NormalFoot.lean) and [CollarMap](CollarMap.lean).

## 4. Comparison with smooth fields

Let $J(f)=\int\|D^2f\|_*$. For smooth compact fields supported in $a\Omega$ with positive volume, the rescaling $f(ax)$ gives $K V(f)\le5a^2J(f)$. The Hessian in [SmoothPlate](SmoothPlate.lean) uses iterated coordinate derivatives. Symmetry, the eigenvalue formula, vanishing integrated trace and restriction of the energy to the plate are checked in the proof.

We first show, for each vector $v$ and each nonnegative smooth compact test $\psi$,

$$
\int u\,\partial_{vv}\psi\le d\int_{\rm turn} g_s(n_s\cdot v)^2\psi(z_s)\,ds .
$$

Use the unscaled centered second difference at steps $\pm hv$. Its positive part on $u$ can occur only across an exit of the body. Use charts $x=z_s+tv$ for $|t|\le h$, $n_s\cdot v>0$ and a second chart for $-v$. A line parallel to $v$ has just one forward endpoint with strictly positive normal projection, so each chart is injective on a half-open turn. The absolute Jacobian is $d(n_s\cdot v)$. A positive endpoint value in the difference and an opposite endpoint outside give the required exit by continuity and strict interior support. The positive part is at most $(h-|t|)g_s(n_s\cdot v)$. For $t\ge0$ use the supporting plane directly. For $t<0$ interpolate from $t-h$ to zero by concavity, obtaining $u(z_s+tv)\ge(-t)/(h-t)\,u(z_s+(t-h)v)$ if the latter value is positive. The same bound follows. Change variables and use $\int_{-h}^h(h-|t|)\,dt=h^2$. Transfer differences to the test by translation, divide by $h^2$ and pass to the limit by uniform continuity of the test and its second derivatives on the relevant compact sets. See [RayChart](RayChart.lean), [RayCover](RayCover.lean), [RayGap](RayGap.lean) and [WeakBound](WeakBound.lean).

Choose a nonnegative smooth kernel $\psi$ of mass one with compact support in $\epsilon\Omega$. Write $f=u*\psi$. The test inequality with translated reflected kernels gives

$$
D^2f=P-Q,\qquad
P(x)=d\int_{\rm turn} g_s\psi(x-z_s)n_s\otimes n_s\,ds,\qquad P,Q\succeq0 .
$$

Both traces integrate to one, by Fubini and the vanishing integral of the Laplacian. Thus $V(f)=M$, $J(f)\le2$ and the support fits in $(1+2\epsilon)\Omega$. Letting $\epsilon$ tend to zero yields $KM\le10$. See [BoundaryMatrix](BoundaryMatrix.lean), [BlurEnergy](BlurEnergy.lean) and [PressureUpper](PressureUpper.lean).

## 5. Local averaging under hypothetical equality

Suppose $KM=10$. Fix a short closed parameter interval around any free point, meaning $z_s\in\Omega$, and a smooth cutoff $0\le\chi\le1$ supported compactly in $\Omega$ and identically one on a neighborhood of this arc. Use a kernel as above with $\epsilon\le h^2$ and $h$ small. All constants below may depend on the arc and cutoff, independently of this finer kernel.

For any smooth compact field split as above set
$T=\operatorname{tr}(P+Q)$ and $S=T-\|P-Q\|_*$. Then
$S\ge0$ and $2\operatorname{tr}(PQ)\le TS$.
In dimension two the nuclear norm is the maximum of the absolute trace and the Euclidean length of the vector of diagonal difference and twice the off-diagonal entry. For a positive matrix that length is bounded by the trace. For the trace branch use $\operatorname{tr}(PQ)\le\operatorname{tr}(P)\operatorname{tr}(Q)$. For the other branch expand squares to get $T^2-\|P-Q\|_*^2\ge4\operatorname{tr}(PQ)$, then use $T+\|P-Q\|_*\le2T$. See [Cancellation](Cancellation.lean).

For $|w|=h$ use the uniform segment mean $A_w f(x)=E f(x+t b)$ where $b=\pm w$ has equal probabilities and $t$ is uniform on $[0,1]$. Put $\rho=\chi^2$ and
$\beta=4|\nabla\chi|^2+|\rho_{11}|+|\rho_{12}|+|\rho_{22}|\le B_0$.
Replace $f$ by $(1-\rho)f+\rho A_w f$. We need a positive splitting with small **integrated** extra trace even when derivatives of the kernel are large.

For each of $D=P,Q$ write $D_t=D(x+tb)$ and likewise for $T_t$. The new quadratic form on $v$ is

$$
(1-\rho)D(x)[v]+E\left[
\rho D_t[v]+2(1-t)\partial_v\rho\,D_t[v,b]
+\tfrac12(1-t)^2\partial_{vv}\rho\, D_t[b]
+2\beta |v|^2 h^2 T_t
\right].
$$

Here two arguments denote the bilinear form. In the difference the last terms cancel. The first derivative difference is given by integrating the mixed second derivative with weight $1-t$. The value difference uses $(1-t)^2/2$ after integrating twice, since the signed linear terms cancel. The product rule now gives the exact Hessian. Positivity follows by completing the square at $\chi v+2(1-t)\partial_v\chi\, b$ and bounding the remaining negative contribution by the last term using $D_t[b]\le h^2 T_t$.

To integrate, move translations onto the coefficients. The mean of $\rho(y-tb)-\rho(y)$ is bounded by $B_0 h^2$ in absolute value by paired signs and Taylor's formula. The term involving $\partial_v\rho$ has zero constant contribution, and its variation is $O(B_0h)$ multiplied by a mixed entry bounded by $hT$ for unit $v$. The other terms already have two powers of $h$. Summing the coordinate estimates gives an increase at most $12B_0h^2\int T$ for each trace. The same paired weight estimate gives volume at least $(1-B_0h^2)V(f)$ for nonnegative $f$. See [SweptForm](SweptForm.lean), [SpliceSplit](SpliceSplit.lean), [AdjointBound](AdjointBound.lean), [LocalTrace](LocalTrace.lean) and [LocalVolume](LocalVolume.lean).

Do this successively in the coordinate directions. The modified field still fits in $(1+2h^2)\Omega$, has volume at least $(1-B_0 h^2)^2 M$ and total integrated trace at most $2(1+24B_0h^2)^2$. The scaling inequality and $KM=10$ therefore imply for the new slack

$$
0\le\int S_{\rm new}
\le 2(1+24B_0h^2)^2-\frac{2(1-B_0h^2)^2}{(1+2h^2)^2}=O(h^2).
$$

On the smaller neighborhood of the arc the new matrices are precisely the uniform square means $\bar P,\bar Q$ on $x+[-h,h]^2$. See [DoubleSplice](DoubleSplice.lean), [PatchEquality](PatchEquality.lean) and [LocalSlack](LocalSlack.lean).

## 6. From cancellation to a cubic deficit

Distances between centers in this paragraph use the maximum norm. For a center within $h/4$ of $z_s$, the square contains all the kernel mass from a parameter interval of length at least $c h$ by the bounded speed and kernel support. Thus $\operatorname{tr}\bar P\ge c'/h$ since $g$ has positive minimum. Every contributing normal differs from $n_s$ by $O(h)$ by the Lipschitz estimate in position. Also
$\operatorname{tr}\bar Q\le\operatorname{tr}\bar P+2\operatorname{Lip}(u)/h$
by integrating the two second derivatives of $f$ across the square and using its inherited Lipschitz bound. Consequently the ratio of total mean trace to $\operatorname{tr}\bar P$ is bounded. For positive $D$ use
$D[v]\le2D[w]+2\operatorname{tr}D\,|v-w|^2$.
Average this for $D=\bar Q$, $v=n_s$ and $w$ the normals contributing to $\bar P$. The mixed trace bound gives

$$
\bar Q[n_s]\le c_1 S_{\rm new}(x)+c_2 h^2\operatorname{tr}\bar Q(x).
$$

See [TraceControl](TraceControl.lean), [SpreadKernel](SpreadKernel.lean) and [TraceLower](TraceLower.lean).

Put $r=h/8$, and let $0<\eta<r$. Restrict $G$ to the chosen interval of length at most $1/4$ and $\eta/2\le t\le r$. Its inverse is uniformly Lipschitz. Depth controls the difference of the two $t$ values, and the shorter-arc inverse estimate controls the parameter difference by the spatial difference plus that depth difference and $O(r)$ times the parameter difference. Absorb the last term. Thus integration in parameters of a nonnegative function of $G$ is bounded by a fixed multiple of its area integral on the image. This follows by applying the Lipschitz image bound for two-dimensional Hausdorff measure to the inverse and using proportionality to area. See [InverseArea](InverseArea.lean) and [NormalInverse](NormalInverse.lean).

For each center $x$ keep parameters with $G(s,t)$ within $h/8$ of $x$. If there are any, fix one reference normal. All such normals differ from it by $O(h)$ and the center lies within $h/4$ of the reference boundary point. Apply the quadratic form comparison again, then the inverse estimate and enlarge the area integral to the square. The parameter integral of $Q(G(s,t))[n_s]$ over the kept parameters is at most
$c h^2(S_{\rm new}(x)+h^2\operatorname{tr}\bar Q(x))$.
Integrate in centers. Each parameter pair is counted on area $h^2/16$. The integrated mean trace of $Q$ equals one, so

$$
\int_{\rm arc}\int_{\eta/2}^r Q(G(s,t))[n_s]\,dt\,ds=O(h^2).
$$

See [DoubleCount](DoubleCount.lean), [RegionCost](RegionCost.lean) and [TubeEstimate](TubeEstimate.lean).

Write $F(r,s)=rg_s-u(G(s,r))\ge0$. For each sufficiently small $r$, choose $\eta$ so small that $u(G(s,\eta))\ge\eta(g_s-r^2)$ uniformly, by the active plane estimate in Section 3. Choose the kernel still finer so $\|f-u\|_\infty\le\eta r^2$. At $\eta/2$ use the upper supporting plane. The secant slope of $f(G(s,\cdot))$ on $[\eta/2,\eta]$ is at least $g_s-6r^2$. Its second derivative is bounded below by $-Q(G(s,t))[n_s]$. Integrating from a mean-value point to bound later slopes and transferring back to $u$ gives
$F(r,s)\le 7r^3+r\int_{\eta/2}^r Q(G(s,t))[n_s]\,dt$.
Thus on every such free arc

$$ \int_{\rm arc} F(r,s)\,ds=O(r^3). $$

The order of choices matters. All estimates for the tube are uniform in the final smoothing radius. See [InwardSlope](InwardSlope.lean), [SecantEstimate](SecantEstimate.lean) and [LocalRigidity](LocalRigidity.lean).

## 7. Rigidity and the distance bound

The support at $z_t$ evaluated at $G(s,r)$ and the quadratic tangent error give $u(G(s,r))\le r g_t+c(t-s)^2$. Interchanging parameters and using nonnegative deficits gives

$$ r |g_s-g_t|\le F(r,s)+F(r,t)+c(t-s)^2. $$

Put $r=\tau^2$ and $t=s+\tau^3$. Integrate from $x$ to $y$ strictly inside the arc, divide by $\tau^5$ and bound the absolute difference of the two moving averages at the endpoints by $O(\tau)$. Continuity gives $g_x=g_y$. Thus $g$ is locally constant on the free part. All contacts on each plate side have a common supporting line, hence a common slope there. The continuous image of the parameter interval can have at most four further values besides the countably many constants on free components. It must be a singleton. See [FiniteShift](FiniteShift.lean), [SlopeDifference](SlopeDifference.lean), [PlateContact](PlateContact.lean) and [DistanceReduction](DistanceReduction.lean).

Let $p=d/2$ be the perimeter and $I$ the integral of distance to the boundary inside the body. Constant slope and unit cost imply $g=1/p$, $I=Mp$. We show $63I<10p$, contradicting Section 1.

Set $R=2/\sqrt5$. At depth at least $t\ge0$ a nonempty inner body has horizontal projection $[m-w,m+w]$. Let $f(q)$ be the sum of the two vertical lengths at $m\pm q$. Its area is $\int_0^w f$. For $0\le\theta\le\pi/2$ use the two projections on $(\pm\cos\theta,\sin\theta)$. Each width is bounded by half the total projected variation of the original closed curve minus $2t$, since a disk of radius $t$ about each point fits in the body. Call the sum of these bounds $W(\theta)$. Comparing the opposite top and bottom endpoints gives

$$
 f(q)\sin\theta+4q\cos\theta\le W(\theta),\qquad
 f(q)+2q\le2\sqrt5(R-t).
$$

The second inequality follows from the four plate walls moved in by $t$. Also $\int_0^{\pi/2}W=p-2\pi t$ by integrating the half-sum of absolute projected unit tangents. It equals $\max(|n_1|\sin\theta,|n_2|\cos\theta)$, whose integral is one by splitting at equality. See [PairedArea](PairedArea.lean) and [SliceBounds](SliceBounds.lean).

For $H,B\ge0$ with $H+B=w$, use $q=H+B\cos\theta$ up to $\cos\alpha=1/\sqrt5$ and $q=B\cos\theta$ from $\alpha$ to $\pi/2$. Integrate the first bound times $B$, filling the interval of length $H$ between the two ranges with the second bound. As $4\sin\alpha+2\cos\alpha=2\sqrt5$, the area is at most

$$
B(p-2\pi t)+2\sqrt5(R-t)H-\pi B^2-2\sqrt5 BH-H^2.
$$

Choosing $H=0$ or $B=0$ and completing squares gives $(p-2\pi t)^2/(4\pi)$ or $5(R-t)^2$. Nonempty levels require $t\le\min(R,p/(2\pi))$. Integration yields $I\le p^3/(24\pi^2)$ or $I\le 5R^3/3$. These prove the desired strict inequality for $p\le2\pi R$ or $p\ge10R$ respectively.

In between, put $a=5-\pi$ and $p=10R-2as$, $0<s<R$. For $t<s$ choose $(H,B)$ proportional to $(\sqrt5(R-s),s-t)$. Substitution gives $(2\lambda-\lambda^2)(5(R-t)^2-a(s-t)^2)$ for proportionality factor $\lambda$. Bound the first factor by one. For $t\ge s$ use the wall bound. Layer integration gives $I\le(5R^3-as^3)/3$. With $x=s/R$ the required comparison reduces to $a(75x-63x^3)<60$. For $x\ge0$ the cubic in parentheses is at most 32 by expanding $63(x-0.63)^2(x+1.26)\ge0$, and $a<1.86$. See [SplitIntegral](SplitIntegral.lean), [SectionEstimates](SectionEstimates.lean), [DistanceCost](DistanceCost.lean) and [Distance](Distance.lean).

This contradiction excludes $KM=10$. Hence $K<10/M\le C$, as claimed.

## Sources and scope

The [proposal by Xinglang Zhang and Zhiqing Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/8669) and their [supporting note](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/proof.md) supplied the normalization, cap identity, scaling and starting chord construction. Their [example](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/roof.json) was consulted during exploration. No numerical bound from that work is needed. The [fixed-side obstruction by Yohtaro Soga](https://github.com/OpenRSI-Foundation/physics-commons/issues/9609) concerns a side limit versus unrestricted caps. Our argument compares unrestricted caps with all smooth tests and does not invoke that result. The localization of the chord loss, the two-scale cancellation argument and the distance comparison above give the strict separation.
