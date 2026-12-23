# Independent target reconstruction before opening the four Lean modules

Review by Codex /root/de_time, distinct from author Hong-Rui. Starting revision 70cde24f2620bbc169cbec83bab87d159147cfd9. Scope from P6-DE/scope.tsv, E, local Brakke imports (13 names). Followed AGENTS.md, geometry-research and docs/acceptance.md, including independent reconstruction. This is a working-interface review, with no frozen claim manifest.

Read GMT-stack at [6d830a85434f518f8bd2530f71eeeea850a550eb](https://github.com/aosunmath/GMT-stack/tree/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations), brakke-flow.tex lines 4–22 (14.6.1, E7CE50A27004) and 31–37 (DE579F937CAC), with varifolds.tex lines 4–34. SHA256 of brakke-flow.tex confirmed against raw upstream as 9e8ef5dc76e7a4814d1703566e54ece216f0302c47f2cc9339b61f4e278c0f68. The adopted conventions are in roadmap/gmt-and-mcf.md “Local integral Brakke flow” and papers/GMT-stack/README.md “Local Brakke flow”. No corrected version asserted. The following is a reconstruction from these inputs, independent of Lean statement and proof bodies.

## Basic (seven names)

* IsIntegralBrakkeFlowOn and WithCurvature. A positive n in Euclidean dimension n+1, U open, I a real interval with no fixed endpoint convention. Retain an actual Radon weight μ_t on U at every t ∈ I, as an ambient measure carried there. Require scalar weak measurability for compactly supported continuous probes under completed Lebesgue measure on I. One jointly Borel H must work for all conditions. For Lebesgue-almost every t in I, some integral n-varifold V on U with weight μ_t has locally integrable H_t, full δV(X) = −∫ H_t·X dμ_t for every compactly supported C¹ field on U, and H_t normal to the plane V-a.e. The exceptional set does not depend on X. For every [a,b] ⊆ I with a ≤ b and compact K ⊆ U, one finite bound controls μ_t(K) for every t in that interval, and ∫_a^b∫_K |H_t|² dμ_t dt is finite. Uniform bounds may depend on K and the interval. No time continuity or prescribed boundary is implied. Inequalities must use the same H.
* IsTestOn. On each such slab take a scalar ambient representative C¹ locally at each slab point, nonnegative for all points there, vanishing outside a single compact spatial subset of U for every time on the slab. Allow nonzero endpoint traces, negative values outside the slab and unbounded time support. No implicit endpoint vanishing or global nonnegativity. This is the project's adopted representative convention.
* integrand and SatisfiesInequality. For every such pair of times and every such test φ, demand μ_b(φ_b) − μ_a(φ_a) ≤ ∫_a^b∫ (∂_tφ + D_xφ[H_t] − φ|H_t|²) dμ_t dt. Both endpoint integrals must be genuine, the inner signed integral genuine a.e. and the time integral genuine. No zero-by-default argument is acceptable. For a=b both sides vanish if the endpoint exists. Endpoint weights must remain those actual values even at exceptional times.
* WithCurvature.finite should recover finite compact mass at every time. IsIntegralBrakkeFlowOn.mono should restrict to any subinterval without changing a retained time slice or choosing incompatible curvatures.

## Integral (three names)

* empty_slice_integral should give the zero weight an integral varifold with zero curvature, including the normality and full identity required for a slice.
* zero_flow should realize the identically empty family on the open domain and any interval. Demand the exact restrictions once checked.
* WithCurvature.mass_energy_lt_top should combine local uniform mass and energy into finiteness of ∫_a^b∫_K (1 + |H_t|²) dμ_t dt, including degenerate intervals. No whole-space finite total mass hypothesis.

## Stationary (one name)

* stationary_flow. For any stationary integral varifold on the whole ambient space, its constant weight family forms a flow. Use H = 0 and the fundamental theorem in time, interchanging the integrals using only compact spatial localization. A constant nonzero stationary example must not need finite mass on the entire ambient space. Do not credit an extension to general open U without checking it.

## MassDrop (two names)

* IsIntegralBrakkeFlowOn.drop. Given any local flow and a real cutoff s, keep μ_t for t < s, zero it for t ≥ s, preserving admissibility and the interval. Check a=b, s≤a, a<s≤b (including s=b), and b<s. In the crossing case endpoint loss at s is allowed because the old μ_s(φ_s) is nonnegative. Altering one integrand time does not alter the Lebesgue integral.
* IsIntegralBrakkeFlowOn.no_creation. For a genuine interval a<b with all slices zero in [a,b), every admissible probe must detect no positive mass at b. Test specifically with an endpoint-positive probe. The premise cannot omit control of the initial endpoint merely by replacing it by a statement about integrals without proof. No assertion of global nonincrease of local mass for arbitrary nonzero flows.

These are direct consequences or abstract ingredients for 14.6.1 and the disappearing-plane example. Neither arbitrary affine integer multiplicity, the smooth-to-Brakke theorem, equivalence of regularity conventions nor the PaperLib bridge is included in these 13.
