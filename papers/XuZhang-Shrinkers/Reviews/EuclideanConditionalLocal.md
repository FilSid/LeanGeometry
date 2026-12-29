# Additional client targets for the supplemental global submersion result

Initial expectation remains at EuclideanExpectationLocal.md. The requested supplemental scope has now been provided, and only two ingredients (ordered translations, parallel frame) have been read. No integration candidate or prior opinion has been received.

On an arbitrary complete Kähler manifold of complex dimension n with nonnegative Ricci form and a global holomorphic Riemannian submersion Z to standard ℂ^d, let H_x = (ker dZ_x)⊥. In the charts V(k) = Fin k → ℂ the Euclidean pairing must be the ℓ² real inner product after the appropriate linear equivalence, not the native sup norm. A global holomorphic map with isometric surjective differential on H at each point is enough. Surjectivity onto the whole base should follow when a point x is chosen. No connectedness is needed beyond each leaf. Cases d = 0 and d = n are included.

For every x ∈ X obtain a single map σ : ℂ^d → X satisfying

* Z ∘ σ = id and σ (Z x) = x,
* joint as needed, in particular holomorphic σ in all charts where defined,
* g_{σ b}(dσ_b u,dσ_b v) = ⟪u,v⟫_ℝ for every b,u,v, with im(dσ_b) = H_{σ b} for all b,
* the image is exactly the whole horizontal leaf through x. An intrinsic criterion suffices, e.g. every piecewise smooth horizontal path from x stays in that image and every image point is horizontally reachable, or an equivalent maximality statement for all connected horizontal immersions through x. Graph, local sections or horizontal inclusion alone do not give a Lean proof of maximality. If using a chart-level criterion, check arbitrary changes of charts, subintervals and that the chosen notion of horizontal path is the genuine one. A section with these properties has canonical inverse given by restriction of the same Z. A tensor isometry in this sense should be distinguished from any extra claim about ambient distance.

For a concrete shrinker use the same geometric data as the chosen global submersion. If its construction uses additional input, name this expressly. The dependency on a global Euclidean submersion and the Bochner conclusion is logically later than XZ L760–765, so this application should be kept separate from the manuscript proof.
