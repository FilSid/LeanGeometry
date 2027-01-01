module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleTangentStabilizer
public import LeanGeometry.Geometry.Complex.OrbitMomentKernel
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitMoments

/-! # Holomorphic local inverses at free lifts and along ordinary branches -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- At a lift of a free orbit there is a holomorphic map on an ambient
neighborhood recovering the lift near the given point. -/
theorem exists_leftInverse_orbitMoments_of_free {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = ⊥) :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ G : Y → E, ContDiffAt ℂ ω G (orbitMoments C.ρ z) ∧
      ∀ᶠ y in 𝓝 z, G (orbitMoments C.ρ y) = y := by
  let := C.finite
  let := Fintype.ofFinite H
  apply exists_contDiffAt_leftInverse_of_injective_fderiv
    (contDiff_orbitMoments C.ρ).contDiffAt
  intro v w he
  rw [← sub_eq_zero, ← map_sub] at he
  refine sub_eq_zero.mp (eq_zero_of_fderiv_orbitMoments_eq_zero_of_fixed C.ρ ?_ he)
  intro g hg
  rw [C.eq_one_of_fix_of_orbitStabilizer_eq_bot hz hs g hg, map_one]
  rfl

/-- On the locus of generic order the restriction to the branch is an
immersion and its tangent parameters can be recovered holomorphically. -/
theorem exists_leftInverse_orbitMoments_of_card_eq (D : Submodule ℂ E) {z : D}
    (hz : (z : E) ∈ C.U)
    (hc : Nat.card (orbitStabilizer (C.proj z.val)) = Nat.card (linearFixingSubgroup C.ρ D)) :
    letI := C.finite
    letI := Fintype.ofFinite H
    Function.Injective (fderiv ℂ (orbitMoments C.ρ ∘ D.subtypeL) z) ∧
      ∃ G : Y → D, ContDiffAt ℂ ω G (orbitMoments C.ρ z.val) ∧
        ∀ᶠ y : D in 𝓝 z, G (orbitMoments C.ρ y.val) = y := by
  let := C.finite
  let := Fintype.ofFinite H
  exact exists_leftInverse_orbitMoments_subtype C.ρ D z
    (C.fix_tangent_of_card_orbitStabilizer_eq D hz z.property hc)

/-- Choose the embedding once for the whole chart. At any free lift,
every holomorphic germ extends through these coordinates. -/
theorem exists_orbitMoments_extend_of_free :
    letI := C.finite
    letI := Fintype.ofFinite H
    ∃ P : Q → Y, IsEmbedding (fun q : C.V ↦ P q.val) ∧
      (∀ z ∈ C.U, P (C.proj z) = orbitMoments C.ρ z) ∧
      ∀ z ∈ C.U, orbitStabilizer (C.proj z) = ⊥ →
        ∀ f : E → ℂ, ContDiffAt ℂ ω f z →
        ∃ F : Y → ℂ, ContDiffAt ℂ ω F (P (C.proj z)) ∧
          ∀ᶠ y in 𝓝 z, F (P (C.proj y)) = f y := by
  let := C.finite
  let := Fintype.ofFinite H
  obtain ⟨P, hP, he, -⟩ := C.exists_orbitMoments_comp_proj
  refine ⟨P, he, hP, fun z hz hs f hf ↦ ?_⟩
  obtain ⟨G, hG, h⟩ := C.exists_leftInverse_orbitMoments_of_free hz hs
  have hd : ContDiffAt ℂ ω f (G (orbitMoments C.ρ z)) := h.self_of_nhds.symm ▸ hf
  refine ⟨f ∘ G, ?_, ?_⟩
  · rw [hP z hz]
    exact hd.comp _ hG
  · filter_upwards [C.isOpen_U.mem_nhds hz, h] with y hy hy'
    rw [hP y hy, Function.comp_apply, hy']

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
