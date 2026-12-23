# P6.1 D — independent target, before reading either LeanGeometry implementation

Independent session /root/de_integral. Initial checkout 70cde24f2620bbc169cbec83bab87d159147cfd9. Two public imports and twelve entries from scope.tsv. The general transfer of integrality and the flow theorems are separate reviews.

## Primary evidence

I checked GMT-stack 6d830a85434f518f8bd2530f71eeeea850a550eb, content/gmt-foundations. The Git blobs match the recorded tree. In particular varifolds.tex was read directly from the revision and verified in memory.

| Passage | Git blob |
| --- | --- |
| varifolds.tex lines 4–39, definitions def:varifold, def:rectifiable-varifold, def:first-variation and prop:plane-stationary | 132e50a64391546b19814771151609c7fca3d851 |
| rectifiability.tex lines 4–10, 24–44, def:rectifiable-set, def:approximate-tangent, thm:rectifiable-tangents | c123e5a188bc0b430712df5504bbd5d35b884c4c |
| brakke-flow.tex, ex:brakke-disappearing-plane, for intended use | ec4f6ec203497f19e8b45b891879fe6205864baa |

Also checked PaperLib 91adefe6461210c45db016e24d90cbff62062886, MeasureTheory/Geometric/Varifold.lean (flatPlaneVarifold at line 873) and VarifoldExcess.lean (isStationaryVarifoldOn_flatPlaneVarifold at line 59). No source correction assumed. P6.1 D as advertised in roadmap/README.md covers only the unit linear plane specialization.

## GMT.Varifold.Integral

For open U in Euclidean n-space and 1 ≤ m < n, a nonnegative Radon measure V on U times the unoriented m-Grassmannian records position and plane jointly. Representing it in ambient space by extension by zero must allow mass unbounded on approach to the boundary. For given V and U the representation data are one set M ⊆ U, one positive finite measurable multiplicity θ on M, one measurable choice T of m-planes agreeing a.e. with the approximate tangent of the *unweighted* carrier, with the following simultaneous properties.

* M is Hausdorff measurable and covered up to an H^m-null subset by countably many Lipschitz images of R^m. H^m on M is finite on every compact in U. The tangent convention uses all compactly supported continuous functions and r → 0 from above, with factor r^(−m), limit H^m on the linear tangent with multiplicity one.
* For every compact K ⊆ U the integral of θ over M ∩ K is finite. V equals the pushforward of θ (H^m restricted to M) by x ↦ (x,T x). Thus its first marginal is exactly θ (H^m restricted to M). A matching marginal alone cannot force the plane. Null changes in multiplicity or tangent must not change the measure.
* Rectifiability asks for such a representation. Integrality asks for such a representation with θ integer a.e. for the same M, hence positive integer a.e. Integrality implies rectifiability. For any open U the empty carrier witnesses integrality of the zero measure. There must be no positive dimension restriction silently needed in extensions beyond the source.
* Check the extent to which Borel representatives, zero extensions, measurable plane selections and a.e. tangent existence are supplied or required. Recording data for a representation has a different scope from constructing representatives and tangents for every source M, θ.

## Compat.Varifold.Plane

For every m-dimensional linear subspace P in Euclidean space (finite real inner product space also suffices), take V = (x ↦ (x,P))_* (H^m restricted to P). Its transfer to the orthogonal projection model must equal PaperLib's flatPlaneVarifold m P as a joint measure, its weight must be H^m restricted to P, and V must be nonzero, integral, and stationary on the whole space. The compactly supported C¹ first variations must vanish with actual integrability. No bounded plane or finite total mass assumption. If m = 0 is admitted, H⁰ counts points, V is one atom at (0,{0}), and all tangential derivatives vanish. Check m = n and impossible ranks independently. The source proposition permits positive real constants and affine translations and the disappearing example permits positive integer weights on affine planes. These broader results remain outside the twelve-name claim.

## Independent discriminators to try

Use a client extracting the joint distribution and the weighted spatial marginal from a representation. Test a nonzero measure that cannot have a representation despite simple support, and verify the distinction between dimension-zero counting and positive-dimensional atomlessness. Test arbitrary plane coordinates in the transfer and full and zero ranks without assuming rank positivity. The lead checks fractional multiplicity separately.
