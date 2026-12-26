module

public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
public import LeanGeometry.Ilmanen1995.QuantitativeComponentGraphs
public import LeanGeometry.Ilmanen1995.ClosedDiscreteConcentration
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Bases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth regular immersed self-shrinker `(Y, θ_Y)` over `N \ Q` (Ilmanen 1995, Theorem 1, Step 3)

This module constructs the smooth 2-dimensional manifold without boundary `Y` and the
smooth immersion `θ_Y : Y → E` over the regular locus `N \ Q` from a compatible countable
atlas of embedded `C^∞` projected single-sheet self-shrinker graph charts directly via the
quotient of the disjoint union `Σ i, ↥(V i)`.

Main declarations:
- `not_disjoint_of_area_upper_and_two_lower` and `unique_component_of_area_upper_and_lower`:
  the `3/4 + 3/4 > 9/8` arithmetic uniqueness lemma ensuring transitivity of
  component-tracking overlaps inside a unit-density sheet.
- `EmbeddedShrinkerChartAtlas`: a countable family of `C^∞` projected single-sheet
  self-shrinker graph charts `(U i, p i, V i, G i)` in an arbitrary finite-dimensional
  real inner product space `E`, together with a reflexive, symmetric, transitive,
  open-in-charts and relatively-closed overlap relation `O : ι → ι → Set E`.
- `EmbeddedShrinkerChartAtlas.manifold`: the resulting `C^∞` 2-manifold without boundary
  (`ChartedSpace (ℝ × ℝ)`, `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞`, `T2Space`, `SecondCountableTopology`).
- `EmbeddedShrinkerChartAtlas.immersion`: the smooth immersion `θ_Y : Y → E` satisfying:
  - `contMDiff_immersion`: `ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ θ_Y`,
  - `injective_mfderiv_immersion`: `∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) θ_Y q)`,
  - `range_immersion`: `range θ_Y = ⋃ i, D i ∩ U i`,
  - `shrinker_chart_at`: every point lies in a chart satisfying `chartShrinkerResidual 1 (G i) frame 0 a = 0`,
  - `fiberEquiv`: exact fiber equivalence with the quotient of covering sheet indices by `O`,
  - `isCompact_preimage_of_finite_cover`: properness over compact subsets with finite sheet cover.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section ComponentUniqueness

/-- Arithmetic uniqueness of a connected component inside a unit-density sheet:
if a measurable subset `A` has area `< π * (9 / 8) * ρ ^ 2` inside `B`, and two
disjoint measurable subsets `C₁, C₂ ⊆ A ∩ B` each have area `≥ π * (3 / 4) * ρ ^ 2`,
then they cannot be disjoint (`False`). -/
public theorem not_disjoint_of_area_upper_and_two_lower
    {M : Type*} [MeasurableSpace M] {μ : Measure M} {A B C₁ C₂ : Set M} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hC₂_meas : MeasurableSet C₂)
    (hC₁_sub : C₁ ⊆ A ∩ B) (hC₂_sub : C₂ ⊆ A ∩ B)
    (hdisj : Disjoint C₁ C₂)
    (hupper : μ.real (A ∩ B) < Real.pi * (9 / 8) * ρ ^ 2)
    (hfin : μ (A ∩ B) ≠ ⊤)
    (hlow₁ : Real.pi * (3 / 4) * ρ ^ 2 ≤ μ.real C₁)
    (hlow₂ : Real.pi * (3 / 4) * ρ ^ 2 ≤ μ.real C₂) : False := by
  have hsub : C₁ ∪ C₂ ⊆ A ∩ B := union_subset hC₁_sub hC₂_sub
  have hsum : μ.real C₁ + μ.real C₂ ≤ μ.real (A ∩ B) := by
    rw [← measureReal_union hdisj hC₂_meas
      (ne_top_of_le_ne_top hfin (measure_mono hC₁_sub))
      (ne_top_of_le_ne_top hfin (measure_mono hC₂_sub))]
    exact measureReal_mono hsub hfin
  have hpiρ : 0 < Real.pi * ρ ^ 2 := by positivity
  linarith

/-- If `C₁` and `C₂` are connected components of a closed preimage contained in
a single component `A` of a larger cut, and each meets `B` with area `≥ π * (3 / 4) * ρ ^ 2`
while `A ∩ B` has area `< π * (9 / 8) * ρ ^ 2`, then `C₁ = C₂`. -/
public theorem unique_component_of_area_upper_and_lower
    {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {A B : Set M} {ι : Type*} {C : ι → Set M} {i₁ i₂ : ι} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hC_meas : ∀ i, MeasurableSet (C i))
    (hC_disj : Pairwise (Disjoint on C))
    (hC_sub : ∀ i, C i ⊆ A)
    (hupper : μ.real (A ∩ B) < Real.pi * (9 / 8) * ρ ^ 2)
    (hfin : μ (A ∩ B) ≠ ⊤)
    (hlow₁ : Real.pi * (3 / 4) * ρ ^ 2 ≤ μ.real (C i₁ ∩ B))
    (hlow₂ : Real.pi * (3 / 4) * ρ ^ 2 ≤ μ.real (C i₂ ∩ B))
    (hB_meas : MeasurableSet B) : i₁ = i₂ := by
  by_contra hne
  exact not_disjoint_of_area_upper_and_two_lower hρ
    ((hC_meas i₂).inter hB_meas)
    (inter_subset_inter_left B (hC_sub i₁))
    (inter_subset_inter_left B (hC_sub i₂))
    ((hC_disj hne).mono inter_subset_left inter_subset_left)
    hupper hfin hlow₁ hlow₂

end ComponentUniqueness

section GlueAtlas

/-- A countable compatible atlas of `C^∞` embedded projected single-sheet self-shrinker
graph patches in an arbitrary finite-dimensional real inner product space `E`, with a
gluing equivalence relation `O i j ⊆ (D i ∩ U i) ∩ (D j ∩ U j)` that is open in each
chart domain and closed inside the ambient intersection `(D i ∩ U i) ∩ (D j ∩ U j)`. -/
public structure EmbeddedShrinkerChartAtlas (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  /-- Countable sheet index type. -/
  ι : Type
  [countable_ι : Countable ι]
  [decidableEq_ι : DecidableEq ι]
  /-- Ambient open window for sheet `i`. -/
  U : ι → Set E
  /-- Underlying sheet support set (e.g. `(surfaceVarifoldMass (V i)).support`). -/
  D : ι → Set E
  /-- Linear projection onto the reference plane `ℝ × ℝ`. -/
  p : ι → E →L[ℝ] Plane
  /-- Open chart domain in `ℝ × ℝ`. -/
  V : ι → Set Plane
  /-- Graph parametrization `G i : ℝ × ℝ → E`. -/
  G : ι → Plane → E
  /-- Each sheet is a projected `C¹` surface chart. -/
  chart : ∀ i, IsProjectedSurfaceChart (D i) (U i) (p i) (V i) (G i)
  /-- Each sheet parametrization is `C^∞` on `V i`. -/
  smooth : ∀ i, ContDiffOn ℝ ∞ (G i) (V i)
  /-- Each sheet satisfies the classical self-shrinker equation (5) `H + x⊥ / 2 = 0`. -/
  shrinker : ∀ i, ∀ a ∈ V i, chartShrinkerResidual 1 (G i) frame 0 a = 0
  /-- Gluing overlap set in `E` between sheets `i` and `j`. -/
  O : ι → ι → Set E
  /-- Reflexivity: each sheet glues to itself everywhere on `D i ∩ U i`. -/
  O_refl : ∀ i, O i i = D i ∩ U i
  /-- Symmetry of overlaps. -/
  O_symm : ∀ i j, O i j = O j i
  /-- Transitivity of overlaps. -/
  O_trans : ∀ i j k, O i j ∩ O j k ⊆ O i k
  /-- Overlaps lie inside both sheets. -/
  O_sub : ∀ i j, O i j ⊆ (D i ∩ U i) ∩ (D j ∩ U j)
  /-- Overlaps are open in each chart domain. -/
  isOpen_preimage_O : ∀ i j, IsOpen (V i ∩ G i ⁻¹' O i j)
  /-- Overlaps are closed relative to the ambient intersection (gives `T2Space`). -/
  isClosed_O_in_inter : ∀ i j, ∃ C : Set E, IsClosed C ∧ O i j = ((D i ∩ U i) ∩ (D j ∩ U j)) ∩ C

namespace EmbeddedShrinkerChartAtlas

attribute [instance] EmbeddedShrinkerChartAtlas.countable_ι
attribute [instance] EmbeddedShrinkerChartAtlas.decidableEq_ι

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (A : EmbeddedShrinkerChartAtlas E)

/-- The overlap domain in `ℝ × ℝ` for pair `(i, j)`. -/
@[expose] public def overlap (i j : A.ι) : Set Plane :=
  A.V i ∩ A.G i ⁻¹' A.O i j

public theorem isOpen_overlap (i j : A.ι) : IsOpen (A.overlap i j) :=
  A.isOpen_preimage_O i j

public theorem isOpen_V (i : A.ι) : IsOpen (A.V i) :=
  (A.chart i).2.1

public theorem isOpen_U (i : A.ι) : IsOpen (A.U i) :=
  (A.chart i).1

theorem mem_V_of_mem_overlap {i j : A.ι} {a : Plane} (ha : a ∈ A.overlap i j) :
    A.p j (A.G i a) ∈ A.V j ∧ A.G j (A.p j (A.G i a)) = A.G i a := by
  have hmem : A.G i a ∈ A.D j ∩ A.U j := (A.O_sub i j ha.2).2
  exact (A.chart j).regular.1 (A.G i a) hmem

/-- Disjoint union of all open chart domains. -/
public abbrev Raw := Σ i : A.ι, ↥(A.V i)

/-- The gluing equivalence relation on `Raw`. -/
@[expose] public def relSetoid : Setoid A.Raw where
  r x y := A.G x.1 x.2.val = A.G y.1 y.2.val ∧ A.G x.1 x.2.val ∈ A.O x.1 y.1
  iseqv :=
    { refl := fun x ↦ ⟨rfl, A.O_refl x.1 ▸ ((A.chart x.1).regular.2.2 x.2.val x.2.property).1⟩
      symm := fun {x y} ⟨hG, hO⟩ ↦ ⟨hG.symm, by rw [← hG, A.O_symm]; exact hO⟩
      trans := fun {x y z} ⟨hG₁, hO₁⟩ ⟨hG₂, hO₂⟩ ↦
        ⟨hG₁.trans hG₂, A.O_trans x.1 y.1 z.1 ⟨hO₁, hG₁ ▸ hO₂⟩⟩ }

/-- The glued smooth 2-manifold without boundary `Y`. -/
@[expose] public def manifold : Type :=
  Quotient A.relSetoid

public instance instTopologicalSpaceManifold : TopologicalSpace A.manifold :=
  inferInstanceAs (TopologicalSpace (Quotient A.relSetoid))

/-- The canonical inclusion of piece `i` into `Y`. -/
@[expose] public def ιMap (i : A.ι) : ↥(A.V i) → A.manifold :=
  fun a ↦ Quotient.mk A.relSetoid ⟨i, a⟩

public theorem ιMap_eq_iff (i j : A.ι) (a : ↥(A.V i)) (b : ↥(A.V j)) :
    A.ιMap i a = A.ιMap j b ↔ A.G i a.val = A.G j b.val ∧ A.G i a.val ∈ A.O i j :=
  Quotient.eq (r := A.relSetoid)

public theorem ιMap_injective (i : A.ι) : Injective (A.ιMap i) := by
  intro a b hab
  have hG : A.G i a.val = A.G i b.val := ((A.ιMap_eq_iff i i a b).mp hab).1
  apply Subtype.ext
  have hp := congrArg (A.p i) hG
  rw [(A.chart i).2.2.2.1 a.val a.property, (A.chart i).2.2.2.1 b.val b.property] at hp
  exact hp

public theorem ιMap_continuous (i : A.ι) : Continuous (A.ιMap i) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

public theorem ιMap_isOpenMap (i : A.ι) : IsOpenMap (A.ιMap i) := by
  intro S hS
  change IsOpen (Quotient.mk A.relSetoid ⁻¹' (A.ιMap i '' S))
  rw [isOpen_sigma_iff]
  intro j
  have hS_plane : IsOpen ((Subtype.val : ↥(A.V i) → Plane) '' S) :=
    (A.isOpen_V i).isOpenEmbedding_subtypeVal.isOpenMap S hS
  have hpre : (fun b : ↥(A.V j) ↦ Quotient.mk A.relSetoid ⟨j, b⟩) ⁻¹' (A.ιMap i '' S) =
      {b : ↥(A.V j) | b.val ∈ A.overlap j i ∧
        A.p i (A.G j b.val) ∈ (Subtype.val : ↥(A.V i) → Plane) '' S} := by
    ext b
    constructor
    · rintro ⟨a, haS, hab⟩
      obtain ⟨hG, hO⟩ := (A.ιMap_eq_iff i j a b).mp hab
      have hOji : A.G j b.val ∈ A.O j i := by rw [← hG, A.O_symm]; exact hO
      refine ⟨⟨b.property, hOji⟩, a, haS, ?_⟩
      rw [← hG, (A.chart i).2.2.2.1 a.val a.property]
    · rintro ⟨hbO, a, haS, hap⟩
      have hmem := A.mem_V_of_mem_overlap hbO
      have hG : A.G i a.val = A.G j b.val := by rw [hap, hmem.2]
      refine ⟨a, haS, (A.ιMap_eq_iff i j a b).mpr ⟨hG, ?_⟩⟩
      rw [hG, A.O_symm]
      exact hbO.2
  change IsOpen ((fun b : ↥(A.V j) ↦ Quotient.mk A.relSetoid ⟨j, b⟩) ⁻¹' (A.ιMap i '' S))
  rw [hpre]
  have h1 : IsOpen {b : ↥(A.V j) | b.val ∈ A.overlap j i} :=
    (A.isOpen_overlap j i).preimage continuous_subtype_val
  have h2 : IsOpen {b : ↥(A.V j) | A.p i (A.G j b.val) ∈ (Subtype.val : ↥(A.V i) → Plane) '' S} :=
    hS_plane.preimage ((A.p i).continuous.comp
      ((A.smooth j).continuousOn.comp_continuous continuous_subtype_val (fun b ↦ b.property)))
  exact h1.inter h2

public theorem ιMap_isOpenEmbedding (i : A.ι) : IsOpenEmbedding (A.ιMap i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (A.ιMap_continuous i) (A.ιMap_injective i) (A.ιMap_isOpenMap i)

public theorem ιMap_surjective (q : A.manifold) : ∃ i a, A.ιMap i a = q := by
  obtain ⟨⟨i, a⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨i, a, rfl⟩

/-- The coordinate chart `OpenPartialHomeomorph A.manifold Plane` associated with sheet `i`. -/
public noncomputable def sheetChart (i : A.ι) [Nonempty ↥(A.V i)] :
    OpenPartialHomeomorph A.manifold Plane :=
  ((A.ιMap_isOpenEmbedding i).toOpenPartialHomeomorph (A.ιMap i)).symm.trans
    ((A.isOpen_V i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

@[simp]
public theorem sheetChart_source (i : A.ι) [Nonempty ↥(A.V i)] :
    (A.sheetChart i).source = range (A.ιMap i) := by
  ext q
  simp only [sheetChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]

@[simp]
public theorem sheetChart_target (i : A.ι) [Nonempty ↥(A.V i)] :
    (A.sheetChart i).target = A.V i := by
  ext z
  simp only [sheetChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, preimage_univ, inter_univ, Subtype.range_coe]

@[simp]
public theorem sheetChart_apply (i : A.ι) [Nonempty ↥(A.V i)] (a : ↥(A.V i)) :
    A.sheetChart i (A.ιMap i a) = a.val := by
  dsimp only [sheetChart, OpenPartialHomeomorph.trans_apply]
  change Subtype.val
    (((A.ιMap_isOpenEmbedding i).toOpenPartialHomeomorph (A.ιMap i)).symm (A.ιMap i a)) = a.val
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

@[simp]
public theorem sheetChart_symm_apply (i : A.ι) [Nonempty ↥(A.V i)] (z : Plane) (hz : z ∈ A.V i) :
    (A.sheetChart i).symm z = A.ιMap i ⟨z, hz⟩ := by
  have hz_tgt : z ∈ (A.sheetChart i).target := by rw [A.sheetChart_target]; exact hz
  have h1 : A.sheetChart i ((A.sheetChart i).symm z) = z := (A.sheetChart i).right_inv hz_tgt
  have h2 : A.sheetChart i (A.ιMap i ⟨z, hz⟩) = z := A.sheetChart_apply i ⟨z, hz⟩
  have hs1 : (A.sheetChart i).symm z ∈ (A.sheetChart i).source := (A.sheetChart i).map_target hz_tgt
  have hs2 : A.ιMap i ⟨z, hz⟩ ∈ (A.sheetChart i).source := by
    rw [A.sheetChart_source]; exact ⟨⟨z, hz⟩, rfl⟩
  exact (A.sheetChart i).injOn hs1 hs2 (h1.trans h2.symm)

/-- Transition formula between `sheetChart i` and `sheetChart j`. -/
public theorem sheetChart_trans (i j : A.ι) [Nonempty ↥(A.V i)] [Nonempty ↥(A.V j)] :
    ((A.sheetChart i).symm.trans (A.sheetChart j)).target = A.overlap j i ∧
    ∀ z ∈ A.overlap i j,
      ((A.sheetChart i).symm.trans (A.sheetChart j)) z = A.p j (A.G i z) := by
  constructor
  · ext w
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      sheetChart_target, sheetChart_source, mem_inter_iff, mem_preimage, mem_range]
    constructor
    · rintro ⟨hwj, a, ha⟩
      rw [A.sheetChart_symm_apply j w hwj] at ha
      obtain ⟨hG, hO⟩ := (A.ιMap_eq_iff i j a ⟨w, hwj⟩).mp ha
      refine ⟨hwj, ?_⟩
      rw [mem_preimage, ← hG, A.O_symm]
      exact hO
    · rintro ⟨hwj, hOji⟩
      have hO' : A.G j w ∈ A.O j i := hOji
      have hmem := A.mem_V_of_mem_overlap (i := j) (j := i) ⟨hwj, hO'⟩
      refine ⟨hwj, ⟨A.p i (A.G j w), hmem.1⟩, ?_⟩
      rw [A.sheetChart_symm_apply j w hwj]
      refine (A.ιMap_eq_iff i j _ _).mpr ⟨hmem.2, ?_⟩
      rw [hmem.2, A.O_symm]
      exact hO'
  · intro z hz
    have hzV : z ∈ A.V i := hz.1
    have hmem := A.mem_V_of_mem_overlap hz
    rw [OpenPartialHomeomorph.trans_apply, A.sheetChart_symm_apply i z hzV]
    have hEq : A.ιMap i ⟨z, hzV⟩ = A.ιMap j ⟨A.p j (A.G i z), hmem.1⟩ :=
      (A.ιMap_eq_iff i j _ _).mpr ⟨hmem.2.symm, hz.2⟩
    rw [hEq, A.sheetChart_apply]

/-- Chosen sheet index covering `q : A.manifold`. -/
public noncomputable def chosenIdx (q : A.manifold) : A.ι :=
  (A.ιMap_surjective q).choose

public noncomputable instance instNonemptyVChosen (q : A.manifold) :
    Nonempty ↥(A.V (A.chosenIdx q)) :=
  ⟨(A.ιMap_surjective q).choose_spec.choose⟩

/-- The `ChartedSpace Plane` instance on `A.manifold`. -/
public noncomputable instance instChartedSpaceManifold : ChartedSpace Plane A.manifold where
  atlas := ⋃ (i : A.ι) (_ : Nonempty ↥(A.V i)), {A.sheetChart i}
  chartAt q := A.sheetChart (A.chosenIdx q)
  mem_chart_source q := by
    rw [A.sheetChart_source]
    exact ⟨(A.ιMap_surjective q).choose_spec.choose,
      (A.ιMap_surjective q).choose_spec.choose_spec⟩
  chart_mem_atlas q :=
    mem_iUnion₂.mpr ⟨A.chosenIdx q, inferInstance, mem_singleton _⟩

/-- `A.manifold` is a `C^∞` 2-manifold without boundary. -/
public noncomputable instance instIsManifoldManifold : IsManifold IP ∞ A.manifold := by
  refine { compatible := fun {e₁ e₂} he₁ he₂ ↦ ?_ }
  obtain ⟨i, hi, rfl⟩ := mem_iUnion₂.mp he₁
  obtain ⟨j, hj, rfl⟩ := mem_iUnion₂.mp he₂
  let := hi; let := hj
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have htrans_ij := A.sheetChart_trans i j
  have htrans_ji := A.sheetChart_trans j i
  constructor
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, range_id, inter_univ]
    rw [show ((A.sheetChart i).symm.trans (A.sheetChart j)).source = A.overlap i j by
      have hsymm : ((A.sheetChart i).symm.trans (A.sheetChart j)).source =
          ((A.sheetChart j).symm.trans (A.sheetChart i)).target := by
        rw [← OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm]
      rw [hsymm, htrans_ji.1]]
    refine ContDiffOn.congr ?_ htrans_ij.2
    exact (A.p j).contDiff.contDiffOn.comp
      ((A.smooth i).mono inter_subset_left) (fun _ _ ↦ mem_univ _)
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, range_id, inter_univ]
    rw [htrans_ij.1]
    refine ContDiffOn.congr (f := fun z ↦ A.p i (A.G j z)) ?_ (fun z hz ↦ ?_)
    · exact (A.p i).contDiff.contDiffOn.comp
        ((A.smooth j).mono inter_subset_left) (fun _ _ ↦ mem_univ _)
    · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
      exact htrans_ji.2 z hz

/-- `A.manifold` is second-countable (countable union of open images of open subsets of `ℝ × ℝ`). -/
public instance instSecondCountableTopologyManifold : SecondCountableTopology A.manifold := by
  let b : A.ι → Set (Set A.manifold) := fun i ↦
    (fun s : Set ↥(A.V i) ↦ A.ιMap i '' s) '' TopologicalSpace.countableBasis ↥(A.V i)
  refine ⟨⟨⋃ i, b i, ?_, ?_⟩⟩
  · exact countable_iUnion fun i ↦ (TopologicalSpace.countable_countableBasis ↥(A.V i)).image _
  · refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
    · rintro U hU
      obtain ⟨i, s, hs, rfl⟩ := by simpa [b] using hU
      exact (A.ιMap_isOpenEmbedding i).isOpenMap s
        (TopologicalSpace.isOpen_of_mem_countableBasis hs)
    · intro q U hq hU
      obtain ⟨i, a, rfl⟩ := A.ιMap_surjective q
      have ha : a ∈ A.ιMap i ⁻¹' U := hq
      have hopen : IsOpen (A.ιMap i ⁻¹' U) := hU.preimage (A.ιMap_continuous i)
      obtain ⟨s, hs, has, hsU⟩ :=
        (TopologicalSpace.isBasis_countableBasis ↥(A.V i)).exists_subset_of_mem_open ha hopen
      exact ⟨A.ιMap i '' s, mem_iUnion.mpr ⟨i, s, hs, rfl⟩, ⟨a, has, rfl⟩,
        image_subset_iff.mpr hsU⟩

/-- The canonical immersion `θ_Y : Y → E` agreeing with `G i` on each piece `V i`. -/
@[expose] public noncomputable def immersion : A.manifold → E :=
  Quotient.lift (fun x : A.Raw ↦ A.G x.1 x.2.val) (fun _ _ h ↦ h.1)

@[simp]
public theorem immersion_comp_ιMap (i : A.ι) (a : ↥(A.V i)) :
    A.immersion (A.ιMap i a) = A.G i a.val := rfl

public theorem continuous_immersion : Continuous A.immersion := by
  refine continuous_quot_lift _ (continuous_sigma fun i ↦ ?_)
  exact (A.smooth i).continuousOn.comp_continuous continuous_subtype_val (fun a ↦ a.property)

/-- `A.manifold` is Hausdorff (`T2Space`) because each overlap `O i j` is relatively closed in
`(D i ∩ U i) ∩ (D j ∩ U j)`. -/
public instance instT2SpaceManifold : T2Space A.manifold := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨i, a, rfl⟩ := A.ιMap_surjective x
  obtain ⟨j, b, rfl⟩ := A.ιMap_surjective y
  by_cases hG : A.G i a.val = A.G j b.val
  · have hnotO : A.G i a.val ∉ A.O i j := fun hO ↦ hxy ((A.ιMap_eq_iff i j a b).mpr ⟨hG, hO⟩)
    obtain ⟨C, hC_closed, hO_eq⟩ := A.isClosed_O_in_inter i j
    have ha_mem : A.G i a.val ∈ A.D i ∩ A.U i := ((A.chart i).regular.2.2 a.val a.property).1
    have hb_mem : A.G j b.val ∈ A.D j ∩ A.U j := ((A.chart j).regular.2.2 b.val b.property).1
    have hnotC : A.G i a.val ∉ C := by
      intro hC
      exact hnotO (hO_eq.symm ▸ ⟨⟨ha_mem, hG ▸ hb_mem⟩, hC⟩)
    let W := Cᶜ
    have hW_open : IsOpen W := hC_closed.isOpen_compl
    let Ux := A.ιMap i '' {c : ↥(A.V i) | A.G i c.val ∈ W}
    let Uy := A.ιMap j '' {c : ↥(A.V j) | A.G j c.val ∈ W}
    have hUx_open : IsOpen Ux :=
      (A.ιMap_isOpenEmbedding i).isOpenMap _
        (hW_open.preimage ((A.smooth i).continuousOn.comp_continuous continuous_subtype_val
          (fun c ↦ c.property)))
    have hUy_open : IsOpen Uy :=
      (A.ιMap_isOpenEmbedding j).isOpenMap _
        (hW_open.preimage ((A.smooth j).continuousOn.comp_continuous continuous_subtype_val
          (fun c ↦ c.property)))
    refine ⟨Ux, Uy, hUx_open, hUy_open, ⟨a, hnotC, rfl⟩,
      ⟨b, by change A.G j b.val ∉ C; rw [← hG]; exact hnotC, rfl⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, heq⟩
    have hO : A.G i c₁.val ∈ A.O i j := ((A.ιMap_eq_iff i j c₁ c₂).mp heq.symm).2
    rw [hO_eq] at hO
    exact hc₁ hO.2
  · obtain ⟨Ux, Uy, hUx_open, hUy_open, hx, hy, hdisj⟩ := t2_separation hG
    refine ⟨A.immersion ⁻¹' Ux, A.immersion ⁻¹' Uy,
      hUx_open.preimage A.continuous_immersion,
      hUy_open.preimage A.continuous_immersion,
      by simpa only [mem_preimage, immersion_comp_ιMap] using hx,
      by simpa only [mem_preimage, immersion_comp_ιMap] using hy,
      hdisj.preimage A.immersion⟩

/-- `θ_Y : Y → E` is `C^∞`. -/
public theorem contMDiff_immersion : ContMDiff IP 𝓘(ℝ, E) ∞ A.immersion := by
  intro q
  have hchart : chartAt Plane q = A.sheetChart (A.chosenIdx q) := rfl
  have hq_src : q ∈ (A.sheetChart (A.chosenIdx q)).source := hchart ▸ mem_chart_source Plane q
  have hq_tgt : A.sheetChart (A.chosenIdx q) q ∈ A.V (A.chosenIdx q) := by
    rw [← A.sheetChart_target (A.chosenIdx q)]
    exact (A.sheetChart (A.chosenIdx q)).map_source hq_src
  have hcont_at : ContDiffAt ℝ ∞ (A.G (A.chosenIdx q)) (A.sheetChart (A.chosenIdx q) q) :=
    (A.smooth (A.chosenIdx q)).contDiffAt ((A.isOpen_V (A.chosenIdx q)).mem_nhds hq_tgt)
  rw [contMDiffAt_iff]
  refine ⟨A.continuous_immersion.continuousAt, ?_⟩
  have hEq : (A.immersion ∘ (A.sheetChart (A.chosenIdx q)).symm) =ᶠ[𝓝 (A.sheetChart (A.chosenIdx q) q)]
      A.G (A.chosenIdx q) := by
    filter_upwards [(A.isOpen_V (A.chosenIdx q)).mem_nhds hq_tgt] with z hz
    change A.immersion ((A.sheetChart (A.chosenIdx q)).symm z) = A.G (A.chosenIdx q) z
    rw [A.sheetChart_symm_apply (A.chosenIdx q) z hz, A.immersion_comp_ιMap]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    modelWithCornersSelf_coe, range_id]
  exact (contDiffWithinAt_univ.mpr hcont_at).congr_of_eventuallyEq
    (hEq.filter_mono nhdsWithin_le_nhds) (by
      change A.immersion ((A.sheetChart (A.chosenIdx q)).symm (A.sheetChart (A.chosenIdx q) q)) =
        A.G (A.chosenIdx q) (A.sheetChart (A.chosenIdx q) q)
      rw [A.sheetChart_symm_apply (A.chosenIdx q) (A.sheetChart (A.chosenIdx q) q) hq_tgt,
        A.immersion_comp_ιMap])

/-- `θ_Y : Y → E` is a smooth immersion: its manifold differential is injective at every point. -/
public theorem injective_mfderiv_immersion (q : A.manifold) :
    Injective (mfderiv IP 𝓘(ℝ, E) A.immersion q) := by
  have hchart : chartAt Plane q = A.sheetChart (A.chosenIdx q) := rfl
  have hq_src : q ∈ (A.sheetChart (A.chosenIdx q)).source := hchart ▸ mem_chart_source Plane q
  have hq_tgt : A.sheetChart (A.chosenIdx q) q ∈ A.V (A.chosenIdx q) := by
    rw [← A.sheetChart_target (A.chosenIdx q)]
    exact (A.sheetChart (A.chosenIdx q)).map_source hq_src
  have hG_at : HasFDerivAt (A.G (A.chosenIdx q))
      (fderiv ℝ (A.G (A.chosenIdx q)) (A.sheetChart (A.chosenIdx q) q))
      (A.sheetChart (A.chosenIdx q) q) :=
    (((A.smooth (A.chosenIdx q)).contDiffAt
      ((A.isOpen_V (A.chosenIdx q)).mem_nhds hq_tgt)).differentiableAt (by simp)).hasFDerivAt
  have hEq : (A.immersion ∘ (A.sheetChart (A.chosenIdx q)).symm) =ᶠ[𝓝 (A.sheetChart (A.chosenIdx q) q)]
      A.G (A.chosenIdx q) := by
    filter_upwards [(A.isOpen_V (A.chosenIdx q)).mem_nhds hq_tgt] with z hz
    change A.immersion ((A.sheetChart (A.chosenIdx q)).symm z) = A.G (A.chosenIdx q) z
    rw [A.sheetChart_symm_apply (A.chosenIdx q) z hz, A.immersion_comp_ιMap]
  have hmf_has : HasMFDerivAt IP 𝓘(ℝ, E) A.immersion q
      (fderiv ℝ (A.G (A.chosenIdx q)) (A.sheetChart (A.chosenIdx q) q)) := by
    refine ⟨A.continuous_immersion.continuousAt, ?_⟩
    exact (hG_at.congr_of_eventuallyEq hEq).hasFDerivWithinAt
  rw [hmf_has.mfderiv]
  exact ((A.chart (A.chosenIdx q)).regular.2.2 (A.sheetChart (A.chosenIdx q) q) hq_tgt).2.2.1

/-- The image of `θ_Y` is precisely the union of the covered sheet patches `D i ∩ U i`. -/
public theorem range_immersion : range A.immersion = ⋃ i, A.D i ∩ A.U i := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨i, a, rfl⟩ := A.ιMap_surjective q
    rw [A.immersion_comp_ιMap]
    exact mem_iUnion.mpr ⟨i, ((A.chart i).regular.2.2 a.val a.property).1⟩
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨hpi, hGi⟩ := (A.chart i).regular.1 x hxi
    exact ⟨A.ιMap i ⟨A.p i x, hpi⟩, by rw [A.immersion_comp_ιMap, hGi]⟩

/-- Every point `q : Y` lies in a smooth single-sheet projected self-shrinker graph chart
satisfying the classical equation (5) `chartShrinkerResidual 1 (G i) frame 0 a = 0`. -/
public theorem shrinker_chart_at (q : A.manifold) :
    ∃ (i : A.ι) (a : ↥(A.V i)),
      A.ιMap i a = q ∧
      A.immersion q = A.G i a.val ∧
      IsProjectedSurfaceChart (A.D i) (A.U i) (A.p i) (A.V i) (A.G i) ∧
      ContDiffOn ℝ ∞ (A.G i) (A.V i) ∧
      ∀ z ∈ A.V i, chartShrinkerResidual 1 (A.G i) frame 0 z = 0 := by
  obtain ⟨i, a, rfl⟩ := A.ιMap_surjective q
  exact ⟨i, a, rfl, A.immersion_comp_ιMap i a, A.chart i, A.smooth i, A.shrinker i⟩

/-- Exact setoid on the sheet indices meeting `x : E`, defined by the gluing relation `O`. -/
@[expose] public def fiberSetoid (x : E) : Setoid {i : A.ι // x ∈ A.D i ∩ A.U i} where
  r i j := x ∈ A.O i.val j.val
  iseqv :=
    { refl := fun i ↦ A.O_refl i.val ▸ i.property
      symm := fun {i j} h ↦ A.O_symm i.val j.val ▸ h
      trans := fun {i j k} hij hjk ↦ A.O_trans i.val j.val k.val ⟨hij, hjk⟩ }

/-- The fiber `θ_Y ⁻¹' {x}` is in bijection with the quotient of sheet indices covering `x`
modulo the overlap equivalence relation `O`. -/
public noncomputable def fiberEquiv (x : E) :
    ↥(A.immersion ⁻¹' {x}) ≃ Quotient (A.fiberSetoid x) :=
  let invFun : Quotient (A.fiberSetoid x) → ↥(A.immersion ⁻¹' {x}) :=
    Quotient.lift
      (fun i : {i : A.ι // x ∈ A.D i ∩ A.U i} ↦
        ⟨A.ιMap i.val ⟨A.p i.val x, ((A.chart i.val).regular.1 x i.property).1⟩,
          show A.immersion _ = x by
            rw [A.immersion_comp_ιMap]
            exact ((A.chart i.val).regular.1 x i.property).2⟩)
      (fun i j hij ↦ Subtype.ext <| (A.ιMap_eq_iff i.val j.val _ _).mpr <| by
        rw [((A.chart i.val).regular.1 x i.property).2, ((A.chart j.val).regular.1 x j.property).2]
        exact ⟨rfl, hij⟩)
  (Equiv.ofBijective invFun ⟨
    fun c₁ c₂ h ↦ by
      refine Quotient.inductionOn₂ c₁ c₂ (fun i j hij ↦ ?_) h
      apply Quotient.sound
      have heq := ((A.ιMap_eq_iff i.val j.val _ _).mp (congrArg Subtype.val hij)).2
      rw [((A.chart i.val).regular.1 x i.property).2] at heq
      exact heq,
    fun q ↦ by
      obtain ⟨i, a, ha⟩ := A.ιMap_surjective q.val
      have hGx : A.G i a.val = x := by
        have := congrArg A.immersion ha
        rw [A.immersion_comp_ιMap] at this
        exact this.trans q.property
      have hxi : x ∈ A.D i ∩ A.U i := hGx ▸ ((A.chart i).regular.2.2 a.val a.property).1
      refine ⟨Quotient.mk (A.fiberSetoid x) ⟨i, hxi⟩, Subtype.ext ?_⟩
      change A.ιMap i ⟨A.p i x, _⟩ = q.val
      rw [← ha]
      congr 1
      apply Subtype.ext
      change A.p i x = a.val
      rw [← hGx, (A.chart i).2.2.2.1 a.val a.property]
  ⟩).symm

/-- If a compact set `K ⊆ E` is covered by finitely many sheet windows `U i` (`i ∈ F`),
each sheet `D i ∩ K` is closed and contained in `U i`, and every point of `θ_Y ⁻¹' K`
lies in a sheet of `F`, then `θ_Y ⁻¹' K` is compact. -/
public theorem isCompact_preimage_of_finite_cover {K : Set E} (hK : IsCompact K)
    (F : Finset A.ι)
    (hclosed : ∀ i ∈ F, IsClosed (A.D i ∩ K))
    (hcover : ∀ q : A.manifold, A.immersion q ∈ K → ∃ i ∈ F, ∃ a : ↥(A.V i), A.ιMap i a = q)
    (hsubU : ∀ i ∈ F, A.D i ∩ K ⊆ A.U i) :
    IsCompact (A.immersion ⁻¹' K) := by
  have hsub : A.immersion ⁻¹' K ⊆
      ⋃ i ∈ F, A.ιMap i '' ((fun a : ↥(A.V i) ↦ A.G i a.val) ⁻¹' K) := by
    intro q hq
    obtain ⟨i, hi, a, ha⟩ := hcover q hq
    refine mem_iUnion₂.mpr ⟨i, hi, a, ?_, ha⟩
    change A.G i a.val ∈ K
    have := congrArg A.immersion ha
    rw [A.immersion_comp_ιMap] at this
    exact this.symm ▸ hq
  have hUnion_compact : IsCompact
      (⋃ i ∈ F, A.ιMap i '' ((fun a : ↥(A.V i) ↦ A.G i a.val) ⁻¹' K)) := by
    refine F.isCompact_biUnion fun i hi ↦ ?_
    have hDK_compact : IsCompact (A.D i ∩ K) :=
      hK.of_isClosed_subset (hclosed i hi) inter_subset_right
    have hpre_eq : (fun a : ↥(A.V i) ↦ A.G i a.val) ⁻¹' K =
        (Subtype.val : ↥(A.V i) → Plane) ⁻¹' (A.p i '' (A.D i ∩ K)) := by
      ext a
      constructor
      · intro haK
        refine ⟨A.G i a.val, ⟨((A.chart i).regular.2.2 a.val a.property).1.1, haK⟩,
          (A.chart i).2.2.2.1 a.val a.property⟩
      · rintro ⟨x, ⟨hxD, hxK⟩, hpx⟩
        have hxU : x ∈ A.U i := hsubU i hi ⟨hxD, hxK⟩
        have hGx := ((A.chart i).regular.1 x ⟨hxD, hxU⟩).2
        change A.G i a.val ∈ K
        rw [← hpx, hGx]
        exact hxK
    have himg_compact : IsCompact (A.p i '' (A.D i ∩ K)) := hDK_compact.image (A.p i).continuous
    have hsubV : A.p i '' (A.D i ∩ K) ⊆ A.V i := by
      rintro _ ⟨x, ⟨hxD, hxK⟩, rfl⟩
      exact ((A.chart i).regular.1 x ⟨hxD, hsubU i hi ⟨hxD, hxK⟩⟩).1
    have hpiece_compact : IsCompact
        ((Subtype.val : ↥(A.V i) → Plane) ⁻¹' (A.p i '' (A.D i ∩ K))) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' himg_compact
        (by simpa [Subtype.range_coe] using hsubV)
    rw [hpre_eq]
    exact hpiece_compact.image (A.ιMap_isOpenEmbedding i).continuous
  exact hUnion_compact.of_isClosed_subset
    (hK.isClosed.preimage A.continuous_immersion) hsub

end EmbeddedShrinkerChartAtlas

end GlueAtlas

end LeanGeometry.Ilmanen1995
