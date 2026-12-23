# First variation | independent target before implementation inspection

Source [GMT-stack, varifolds.tex, lines 4–34](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/varifolds.tex#L4-L34), blob 132e50a64391546b19814771151609c7fca3d851. The assigned scope is local first variation plus a distinction between singular variation, weak mean curvature and normality.

Let U be open in a finite dimensional real inner product space E and let V be a nonnegative Radon measure on U × G(m,E). Source dimensions satisfy 1 ≤ m < dim E. A generalization that also covers endpoints is harmless. Use the position marginal μ of V on U. For every ambient C¹ vector field X with compact closed support inside U, set

δV(X) = ∫ tr(Pₛ DX(x)|ₛ) dV(x,S) = ∫ ∑ᵢ ⟪DX(x)eᵢ,eᵢ⟫ dV(x,S),

where Pₛ projects to S and eᵢ is any orthonormal basis of S. Equivalently one may use the ambient trace of Pₛ DX(x) or DX(x) Pₛ. An intrinsic field in C¹_c(U,E) extends by zero, since each boundary point has a neighborhood disjoint from its compact support. The derivative vanishes off that support. Projection topology and compactness of the Grassmannian then give a continuous compactly supported integrand, hence absolute integrability without finite total mass. δV is real linear on this class. Stationarity quantifies over this entire class.

For each relatively compact W inside U, one constant C ≥ 0 must bound |δV(X)| by C sup ‖X‖ for all tests supported in W. Equivalently quantify over compact K ⊂ U, or all scalar bounds M with ‖X‖ ≤ M, keeping C independent of X and M. Neither a derivative bound nor a global uniform constant gives the same definition.

An L¹_loc(μ) field H represents the entire first variation precisely when δV(X) = −∫ ⟪H,X⟫ dμ for every test. Pairings must be integrable. A more general identity can add a singular vector measure term (e.g. ∫ ⟪ν,X⟫ dσ for positive locally finite σ singular to μ with σ-locally integrable density ν). A normalization of ν is only needed to claim that σ is its total variation. Bounded variation alone cannot eliminate the singular term. Normality Pₛ H(x) = 0 for V-a.e. (x,S) is separate. No automatic existence, uniqueness, rectifiability, normality theorem or monotonicity follows from the definitions.

## Applications and controls

A spatial cutoff supported in W should permit using the bound with its own supremum. The absent-singular case at H = 0 should agree with stationarity. A singular term can survive a zero regular density, so the zero-density implication must use full representation or a vanishing boundary term. A nonzero plane dimension and a cutoff equal to one near the point yield a sanity check for an atomic varifold. For X locally the identity centered at that point, the value should be m although X vanishes there. The same field with opposite sign should give −m. An atomic weight therefore cannot supply full weak curvature in this example. A planar patch with boundary motivates the separate singular term.
