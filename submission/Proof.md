# A single concave cap is strictly suboptimal on the clamped rhombus

**Theorem.** In [PC-90969](https://github.com/OpenRSI-Foundation/physics-commons/issues/8669) one has $K<C$.

We prove strictness by contradiction, without estimating the size of the gap. A compactness argument for the cap problem is important here. Ruling out each individual finite cap would not suffice. We show that a minimizing sequence gives a limiting cap with Lipschitz normal and Lipschitz boundary slope. Local averaging near any part of its rim in the open plate would improve the unrestricted quotient unless the slope were constant there. This forces a distance function, which has too high a quotient on the given rhombus.

## 1. Conventions and the comparison value

Write $\Omega=\{|x|+2|y|<2\}$ and $J(u)=|D^2u|_*(\mathbb R^2)$ for Hessian variation with the nuclear norm. Write $V(u)=\int u$. We use two observations of Zhang and Cui in [their supporting note, §§2, 6–8](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/proof.md).

* For a polyhedral cap on $P$, put $g=-\partial_n u$ on its sides, $n$ the outward normal, and $D=\int_{\partial P}g\,ds$. Then $J=2D$. Indeed the interior Hessian is negative semidefinite, the boundary Hessian is $g n\otimes n\,ds$, and the total trace vanishes. For fixed sides and slopes take the minimum of all side planes on $P$ and zero elsewhere. This increases or preserves volume at unchanged cost by concavity.
* Any continuous function supported on $\overline\Omega$ with finite Hessian variation and positive volume gives $K\le5J/V$. Contract its support about zero by a factor tending to one, preserving $J$ in dimension two, then mollify inside $\Omega$. This includes the limiting cap and the deformations below.

Thus $K\le C$. For a convenient elementary upper test for $C$, take a unit pyramid with apex over zero. Use the first-quadrant vertices
$$
 (35,0)/25,\ (33,6)/25,\ (28,11)/25,\ (0,25)/25
$$
and both reflections. The ordering gives a convex polygon in the plate (collinear subdivisions are immaterial). For consecutive unscaled vectors $a,b$ the work contribution is $|a-b|^2/\det(a,b)$ and the triangle area is $\det(a,b)/1250$. The volume is a third of the area. Hence
$$
 C\le60\,\frac{40/210+50/195+980/700}{(210+195+700)/625}
 =\frac{1260500}{20111}<63. \tag{1}
$$
The proposal gives a much stronger upper bound. Only (1) will be needed.

Take a minimizing sequence of side-plane envelopes with $D=1$, and put $V_*=\sup V/D$ over polygonal caps. Then $C=10/V_*$. These volumes are bounded. For indeed $g\ge\max u/4$ on every side by the supporting plane inequality and the diameter bound 4, so $\max u\le4/\operatorname{per}(P)$. Also $|P|\le\operatorname{per}(P)^2/(4\pi)$. Since the volumes tend to a positive limit the perimeters are bounded below, and the heights are bounded above. Discarding finitely many terms, the slopes have a **common positive lower bound** by $g\ge V/(4|\Omega|)$. By convex compactness we may suppose the bases converge in Hausdorff distance to a convex body with interior, since their areas are bounded below. In particular they contain a common disk. No uniform upper bound on the polygon slopes is assumed.

## 2. Cutting one arc

Here is a local refinement of the chord construction in the note. Use a boundary arc of length $l$ on one of the polygons, endpoints anywhere on sides. We take $l$ uniformly small compared to the common disk radius. Cut off that arc by its chord of length $\eta l$, keeping the main piece. Indeed the cut-off part is the convex hull of the short arc and has diameter at most $l$. In the collinear case keep the polygon. Take one chord endpoint as origin for this calculation. Use outward chord normal $\nu$ pointing to the cut-off part, and unit tangent $\tau$ along the chord. Let $\mathbb E$ denote arclength average on the arc, $z$ the boundary position and $b=1/g$. Put
$$
 m=\mathbb E n=\eta\nu,\quad
 e=\mathbb E(n\cdot z),\quad
 q=\mathbb E|n\cdot\tau|,\quad
 \bar b=\mathbb E b,\quad A=\mathbb E g .
$$
The divergence theorem gives $le$ equal to twice the area cut away. The arc has height at most $lq$ above the chord since the absolute derivative of height is $|n\cdot\tau|$. Its projection along the chord has length at most $l$. Thus $0\le e\le2lq$.

Use the new plane $w(x)=-m\cdot x/\bar b$ and set the competitor equal to $\min(u,w_+)$, where $w_+=\max(w,0)$. It is a polygonal cap since on the retained polygon it is a minimum of concave functions. Its cost $D'$ satisfies
$$
 D'\le1-l A+l\eta^2/\bar b .
$$
On retained old sides slopes can only decrease, and the chord slope is at most $\eta/\bar b$. A collinear cut follows by using the same supporting line on the original side.

The key improvement is that the area where volume can be lost is $O(l)$ uniformly, even if some slopes are very large. Let $E$ be the set in $P$ where $u>w_+$. For $x\in E$ the nonnegative slacks
$$
 f_z(x)=n\cdot(z-x)-b u(x)
$$
have average $e-\bar b(u-w)\le e$. In particular $0<u-w\le e/\bar b$. Since $n\cdot z\ge0$ by support at $z$ and our choice of origin,
$$
 \mathbb E |(n-bm/\bar b)\cdot x|
 \le\mathbb E\big[n\cdot z+f_z(x)+b(u-w)\big]\le3e.
$$
For any vector $v$, the strip $|v\cdot x|\le t$ intersects $P$ in area at most $8t/|v|$ if $v\ne0$, by the diameter bound. Taking $t=|v||E|/16$ gives $\int_E|v\cdot x|\ge |v||E|^2/32$. Apply this to $v=n-bm/\bar b$, with $|v|\ge|n\cdot\tau|$, and average. We get $q|E|^2\le96 e|E|$. If $q=0$ there is no loss. Otherwise $|E|\le192l$. Consequently
$$
 0\le V-V'\le384l^2q/\bar b .
$$
Comparing $V'\le V_*D'$ and putting $\xi=V_*-V\to0$ proves
$$
 (A\bar b-1)+(1-|m|^2)\le\frac{384}{V_*}l q+\frac{\xi\bar b}{l V_*}. \tag{2}
$$
Both terms on the left are nonnegative. Since $q^2\le1-|m|^2$ by the choice of tangent, absorption gives, with a fixed constant $c$,
$$
 (A\bar b-1)+(1-|m|^2)\le c(l^2+\xi/l). \tag{3}
$$

## 3. The limiting cap

Parameterize each rim counterclockwise on $\mathbb R/\mathbb Z$ at constant speed equal to its perimeter. These speeds converge to the positive limiting perimeter by the Cauchy perimeter formula. Take uniformly convergent boundary positions by compactness. In this paragraph the symbols for slopes, normals and positions on the sequence carry a subscript $j$.

The mean squared oscillation of $n_j$ on an arc equals $1-|m|^2$. That of $\log g_j$ is at most $A\bar b-1$. Indeed for two positive numbers $(\log a-\log b)^2\le a/b+b/a-2$ by the hyperbolic sine inequality. Average over two independent arc points and divide by two. The logarithms are bounded in $L^2$ by the lower slope bound and $D=1$. From (3) both fields have strongly convergent subsequences in $L^2$. To see this, project onto piecewise constants by averaging on dyadic subintervals of fixed length $h$. The squared error has limsup at most $c' h^2$ by (3). Extract convergent projections for all fine dyadic meshes by a diagonal argument, then use the error bound to get a Cauchy subsequence. Pass also to a.e. convergence. Denote the limits by $n,\log g$.

On **every** short interval of length $h$ the limiting mean squared oscillations are bounded by $c'h^2$. Thus both fields have Lipschitz versions. Indeed shrinking a centered interval by half changes its mean by at most $\sqrt{2c'}h$ by Cauchy–Schwarz. Summing on nested intervals bounds the difference from the Lebesgue value by a constant times $h$. Two nearby Lebesgue values can then be compared to the mean over one common interval of comparable length by the same estimate. In particular $g$ is positive, bounded and Lipschitz. Since the unit tangent is a fixed rotation of the normal, integrating the tangents shows that the limiting curve is $C^{1,1}$ with the given speed and normal. It traces the boundary of the limiting body $P$ once. For example, all the boundary maps are ordered by polar angle about the common disk center, have winding one, and the limiting curve still has these properties by uniform convergence. There are no constant portions since its speed is positive.

Return to arclength $s$ on $\partial P$, with position $z(s)$. Define
$$
 u(x)=\left[\min_s g(s)n(s)\cdot(z(s)-x)\right]_+ .
$$
Its support is $P$. Fatou gives $D=\int g\,ds\le1$. For $x$ interior to $P$ the limsup of the old envelopes is at most each limiting side plane at a parameter of convergence, hence at most $u(x)$ by density and continuity. Outside $P$ the old caps eventually vanish. The common bound on heights gives $V(u)\ge V_*$.

Conversely for **any** positive continuous assignment $g$ on this rim, the displayed envelope satisfies $V(u)\le V_* \int g\,ds$. Inscribe polygons with mesh tending to zero and use a sampled slope from each arc on the corresponding chord. The chord normals converge uniformly to the arc normals by continuity of the unit tangent. The positive parts of the minimum planes converge uniformly on bounded sets by uniform continuity. Collinear subdivisions use the least slope. Thus the costs have limsup at most $\int g\,ds$ and the volumes converge, proving the assertion. For our limit it follows that $D=1$ and $V(u)=V_*$.

The slope $g$ must be constant on each straight boundary segment. Otherwise decrease it continuously in a small subinterval on which it exceeds the minimum on that segment, keeping that minimum unchanged. No envelope value changes and the work decreases, a contradiction. It follows that from inside $P$ the gradient has the uniform boundary trace $-g(s)n(s)$ at differentiability points. Indeed a limiting active plane at a boundary point must have zero value there. Its supporting line has the unique normal there, and contact points with that line form a segment or a singleton, so all such planes have the same gradient. Compactness gives the uniform assertion.

## 4. Local averaging if the two infima agree

The zero extension is Lipschitz. Write
$$
 D^2u=B-A,\qquad B=g\,n\otimes n\,ds\ \text{on }\partial P,\qquad
 A=-D^2u\ \text{in }P^\circ
$$
where the interior measure is extended by zero. Both measures are positive semidefinite. For detail, concavity gives this sign in the interior. Test its negative Laplacian with cutoffs exhausting the interior, linear from zero to one across a thin inner collar (or vanishing first on a smaller collar). Integration by parts and the bounded gradient give uniformly bounded masses, since the collar area is of the order of its thickness. The same cutoff integration componentwise and the uniform gradient trace above give exactly the stated boundary term. Thus $J=2D$ by zero total trace. In particular if $K=C$, the function $u$ is an unrestricted minimizer in the compactly supported finite-Hessian class of §1.

We claim in that event that $g$ is constant on every open arc inside $\Omega$. We give details because smoothing near a clamped side would not be a permissible local comparison.

Fix a compact subarc in $\Omega$ and a slightly larger one there. For small $h>0$ and $|\zeta|\le1$ use the diffeomorphisms
$$
 \Phi_\zeta(x)=x+h\chi(x)\zeta,
$$
with a smooth compactly supported cutoff in $\Omega$ equal to one on a neighborhood of the larger arc. Average $u\circ\Phi_\zeta$ over the uniform unit disk in $\zeta$ to obtain $u_h$. It has the required support and $V(u_h)=V(u)+O(h^2)$ by change of variables, since inverse Jacobians at fixed image point are $1-h\nabla\chi\cdot\zeta+O(h^2)$ uniformly.

The Hessian of the average takes the form
$$
 D^2u_h=B_h-A_h+E_h,\quad A_h,B_h\succeq0,\quad
 \int\operatorname{tr}(B_h+A_h)\le J(u)+O(h^2),\quad
 \|E_h\|_1=O(h^2). \tag{4}
$$
In fact transform each of $A,B$ by pullback and congruence with $D\Phi_\zeta$ and average. In integration against the original measure at $y$, the trace multiplier matrix is
$D\Phi_\zeta D\Phi_\zeta^T/|\det D\Phi_\zeta|$ at $\Phi_\zeta^{-1}y$. This equals the identity plus a term linear in $h\zeta$ plus uniform $O(h^2)$. This proves the trace estimate. The remaining term is the average of
$h D^2\chi(x)(\zeta\cdot\nabla u(\Phi_\zeta(x)))$.
Subtract $\nabla u(x)$ inside the scalar product by symmetry. The $L^1$ difference of the gradients is $O(h)$ by the fundamental theorem along $x+\theta h\chi(x)\zeta$, $0\le\theta\le1$, using bounded inverse Jacobians and finite Hessian variation. This argument applies by mollifying $u$ and passing in $W^{1,1}$. The measure chain rule above follows by the same approximation, changing variables against continuous compactly supported tests.

On the neighborhood of the subarc, $A_h,B_h$ are just disk averages with radius $h$. We have $\operatorname{tr}(A_h+B_h)\le c/h$ there. Indeed $B$ has mass $O(h)$ on such disks by the $C^{1,1}$ graph property and bounded $g$. The trace of $A$ has the same bound by testing $\operatorname{tr} A=\operatorname{tr} B-\Delta u$ with a cutoff on a doubled disk and using bounded $\nabla u$.

For positive semidefinite matrices $U,W$ the cancellation satisfies
$$
 \operatorname{tr}(U+W)-\|U-W\|_*
 \ \ge\ \frac{2\operatorname{tr}(UW)}{\operatorname{tr}(U+W)}
$$
with zero allowed when both vanish. In an eigenbasis of $U-W$ the off-diagonal entries of the two matrices agree. Alternatively, with $P_+$ the nonnegative spectral projection and $P_-=I-P_+$, half the left side is $\operatorname{tr}(P_+ W)+\operatorname{tr}(P_- U)$. Split $U^{1/2} W^{1/2}$ by inserting $P_++P_-$, use the Hilbert–Schmidt triangle inequality and bound the two norms by
$\sqrt{\operatorname{tr}U\,\operatorname{tr}(P_+ W)}$ and
$\sqrt{\operatorname{tr}W\,\operatorname{tr}(P_- U)}$. Cauchy–Schwarz gives the claim.

At points $x$ in the inner collar over the compact arc of thickness $h/4$, let $n_x$ denote the normal at the nearest boundary point. In $B_h(x)$ the scalar weight is at least $c_0/h$ since a boundary interval of length at least $h/2$ lies in the disk and $g$ has positive minimum. All contributing normals differ from $n_x$ by $O(h)$. Thus
$$
 h\operatorname{tr}(A_h B_h)\ge
 c_1 n_x^T A_h n_x-c_2 h^2\operatorname{tr}A_h
$$
by $|a+b|^2\ge |a|^2/2-|b|^2$ applied after taking the positive square root. Minimality gives $J(u_h)\ge J(u)-O(h^2)$. By (4) the integral of the cancellation on the collar is at most $O(h^2)$. Hence the integral there of $n_x^TA_h n_x$ is $O(h^2)$.

It follows over any slightly smaller subarc that
$$
 \int_{0<t<h/8} n^T\,dA\,n=O(h^2), \tag{5}
$$
where $t$ is inward normal distance. Indeed for every $y$ in this smaller collar, the averaging centers $x$ of inward distance between $h/8$ and $h/4$ and boundary parameters within $h/8$ of that of $y$ have area at least $c_3 h^2$ and $|x-y|<h$. Use Fubini and the same square inequality comparing $n_x$ with $n_y$. The error is bounded by $O(h^2)$ times the finite total trace. The collar coordinates used here exist for small thickness by the $C^{1,1}$ property. Locally, normals are Lipschitz as functions of boundary position, so two nearest points at the same small distance must coincide. Conversely a normal segment of small length has its base point nearest by the quadratic tangent error. The normal coordinate Jacobian $1-\kappa t$ is uniformly close to one.

## 5. Why the normal estimate forces constant slope

Write $\tau=z'$ and use coordinates $x=z(s)-t n(s)$. With a smooth test $\psi$ compactly supported on the smaller arc and $a=n$ or $a=\tau$, the distributional identity in these coordinates is
$$
 \int_{0<t<\delta}\psi\,a^T dA\,\tau
 =\int_0^\delta\int \nabla u(z(s)-tn(s))\cdot(\psi(s)a(s))'\,ds\,dt. \tag{6}
$$
Indeed $\partial_s x=(1-\kappa t)\tau$ cancels the area Jacobian and $A=-D^2u$ there. First use a smooth weight compactly supported in $0<t<\delta$ and mollify $u$ in the interior. The test against the Hessian is continuous with compact support and the right side passes by gradient convergence in $L^1$. Let the weights increase to one on the open interval, using finite variation.

With a nonnegative cutoff equal to one on the support of $\psi$ and $a=\tau$, (6) bounds the tangential mass there by $O(\delta)$. By (5) the normal mass is $O(\delta^2)$. Positivity and Cauchy–Schwarz now bound the left side of (6) for $a=n$ by $O(\delta^{3/2})$ (use the positive matrix density with respect to its trace). Divide by $\delta$ and use the boundary gradient trace on the right. Since $n\cdot n'=0$ a.e., we obtain
$$
 0=-\int g(s)\psi'(s)\,ds .
$$
Thus $g$ is constant on each open arc in the plate.

Each line supporting a side of the rhombus intersects $P$ in at most one segment or point. The slope is constant on those segments by §3. Continuity across the finitely many endpoints and isolated contacts therefore makes $g$ constant on the entire rim. The resulting envelope equals $g$ times the distance to the exterior of $P$ in $P$, since this is the minimum of the supporting line distances.

## 6. A distance cap costs at least 63

Put $r=2/\sqrt5$, the inradius of the rhombus, $a=5-\pi$, and $p=\operatorname{per}(P)$. Its unscaled distance integral is $I=\int_0^r |P_t|\,dt$ where $P_t$ consists of centers of closed disks of radius $t$ in $P$. Each nonempty inner body is contained in the concentric rhombus of inradius $r-t$ and has perimeter at most $p-2\pi t$ by inclusion $P_t+t\mathbb B\subset P$ and the perimeter formula. Ignore the last possibly degenerate level. We prove $10p>63 I$.

For $p\le2\pi r$, the disk isoperimetric bound integrated to $p/(2\pi)$ gives $I\le p^3/(24\pi^2)$, which suffices. Otherwise, since $p\le10r$, write $p=10r-2a s$ with $0\le s<r$. At level $0\le t<s$ let $Q$ be the sum of the concentric rhombus of inradius $r-s$ and the disk of radius $s-t$. Steiner's formula gives
$$
 \operatorname{per}(Q)=p-2\pi t,\qquad
 |Q|=5(r-t)^2-a(s-t)^2.
$$
This $Q$ bounds the area of $P_t$ from above. In detail, its surface area measure in the plane consists of $(s-t)d\theta$ and four atoms in the side normals. The integral of the support function of $P_t$ against the uniform part is no greater than for $Q$, by the perimeter bound and Cauchy's formula. At each atom the support function is bounded by $r-t$, attained by $Q$. Thus the mixed area $V(P_t,Q)=\tfrac12\int h_{P_t}\,dS_Q$ is at most $|Q|$. The planar Minkowski inequality $V(P_t,Q)^2\ge |P_t||Q|$ proves the assertion. Equivalently this last inequality follows by comparing the linear terms in Brunn–Minkowski for $Q+\lambda P_t$ at $\lambda=0$.

For $s\le t\le r$ use just the containing rhombus. Integration yields
$$
 I\le(5r^3-a s^3)/3,\qquad
 \frac{10p}{I}\ge75\frac{5-a x}{5-a x^3},\qquad x=s/r .
$$
This is greater than 63 since $75x-63x^3\le32$ on $[0,1]$ and $32(5-\pi)<60$. The cubic estimate follows for instance by expanding $63(x-.63)^2(x+1.26)\ge0$.

Under equality $K=C$, §§3–5 would have produced a cap of quotient $C=10p/I>63$, contradicting (1). This proves $K<C$.

## Scope

The estimate above for distance caps is **not** a lower bound of 63 for general caps. Rather, equality of the two infima would impose the distance form on a cap minimizer. The argument gives no numerical lower bound on $C-K$. It uses the plate normalization, work identity, contraction and chord idea of [Zhang and Cui](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/proof.md) and standard facts of convex geometry and measure integration. The numerical optimization and polynomial certificates in their note are unnecessary for the proof.
