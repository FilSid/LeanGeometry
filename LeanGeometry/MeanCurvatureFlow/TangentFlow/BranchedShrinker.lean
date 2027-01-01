module

public import LeanGeometry.Ilmanen1995.Theorem1BranchedShrinker
public import LeanGeometry.Ilmanen1995.Theorem1Boundary
public import LeanGeometry.Ilmanen1995.BranchedShrinkerMass
public import LeanGeometry.Ilmanen1995.MaterialFrontierChart
public import LeanGeometry.Ilmanen1995.MaterialImmersionTower
public import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
public import LeanGeometry.Ilmanen1995.AtlasAnnularMass
public import LeanGeometry.Ilmanen1995.AtlasAnnularDensity
public import LeanGeometry.Ilmanen1995.PrescribedGraphExhaustion
public import LeanGeometry.Ilmanen1995.Theorem1MaterialCuts
public import LeanGeometry.Ilmanen1995.Theorem1Degrees
public import LeanGeometry.Ilmanen1995.Theorem1MaterialFiberDisks
public import LeanGeometry.Ilmanen1995.Theorem1Quantitative

/-! # Branched self-shrinkers as tangent flows of immersed surfaces

Theorem 1 of Ilmanen (1995), pp. 20–21 and 24–27. For a smooth slicewise
proper flow with bounded initial area ratios and finite capped genus, the
given weak blowup admits a conformal parametrization at time `-1`.
Outside a discrete exceptional set, normalized density counts its sheets.
The open parts of compact material cuts on one subsequence are diffeomorphic
to the corresponding punctured preimages on the parametrizing surface.

Use `LeanGeometry.Ilmanen1995.theorem1_convergent_zoom_branched_shrinker`
to retain a given convergent sequence up to strict extraction.
`theorem1_convergent_zoom_matched_cuts` also retains both preimages of the
region with positive holes, before passage to punctures. For each negative
time, `HasBranchedShrinkerCuts.measure_eq_withDensity_card_fiber` gives
the whole measure by counting fibers of the dilated parametrization.

`theorem1_material_immersion_exhaustion_with_ends` takes (6) and finite genus, with
a prescribed zoom. On the material interiors the comparison immersions
induce metrics with isometric inclusions, as in Step 4. The same
parametrization carries the annuli and their measures over every
active hole, at the selected radius and all smaller positive radii.
`UnconditionalShrinkerAtlasData.exists_annular_ends_with_mass` parametrizes
the actual annuli of the regular atlas on sufficiently small punctured
balls and accounts for their measures.

`theorem1_material_cuts_with_degrees` covers empty material as well.
For nonempty material, `theorem1_quantitative_exhaustion` chooses the
threshold from the initial area bound before choosing the flow. Use
`HasQuantitativeSelection` to obtain the same varifold, curvature
measure, exceptional set and regular inclusion for the marked disks,
Lemma 12 and the filled components. For each admissible outer radius
`r`, all the marked measures cover the cut at a common radius
`r/4 < s < r/2`. The graph estimate applies at radius `s/819200`.
The labels meeting a particular point count the fibre there.
-/
