module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFiberMultiplicity
import TauCeti.Topology.Algebra.ProperAction.Slice
import TauCeti.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Disjoint sheets of a circle quotient chart at a free orbit

In the full invariant domain the inverse image of any subset projected
from a sufficiently small free neighborhood is the union of its translates.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

/-- Almost every transverse parameter represents a free orbit of the circle. -/
theorem ae_orbitStabilizer_proj_eq_bot :
    ∀ᵐ z : E, z ∈ C.U → orbitStabilizer (C.proj z) = ⊥ := by
  let := C.finite
  filter_upwards [ae_free_linear C.ρ MeasureTheory.volume C.injective] with z he hz
  rw [C.orbitStabilizer_proj hz, he, Subgroup.map_bot]

/-- Saturation inside the invariant chart is the union of the translates. -/
theorem inter_preimage_image_proj {S : Set E} (hS : S ⊆ (C.U : Set E)) :
    (C.U : Set E) ∩ C.proj ⁻¹' (C.proj '' S) = ⋃ g : H, C.ρ g '' S := by
  let : SMul H E := (linearSliceAction C.ρ).toSMul
  ext y
  constructor
  · rintro ⟨hy, z, hz, he⟩
    obtain ⟨a, ha⟩ := orbitRel_apply.mp (Quotient.exact he.symm)
    obtain ⟨g, -, hg⟩ := (C.smul_eq_iff z (hS hz) y hy a).mp ha
    exact mem_iUnion.mpr ⟨g, z, hz, hg⟩
  · intro hy
    obtain ⟨g, z, hz, rfl⟩ := mem_iUnion.mp hy
    refine ⟨C.U.smul_mem' g (hS hz), z, hz, ?_⟩
    exact (Quotient.sound (orbitRel_apply.mpr
      ⟨g.val, (C.σ_equivariant z (hS hz) g).symm⟩)).symm

/-- A free orbit has a neighborhood of its lift whose translates are
pairwise disjoint and exhaust every fiber meeting that neighborhood. -/
theorem exists_disjoint_translates_of_orbitStabilizer_eq_bot {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = ⊥) :
    ∃ W : Set E, IsOpen W ∧ z ∈ W ∧ W ⊆ (C.U : Set E) ∧
      Pairwise (fun g h : H ↦ Disjoint (C.ρ g '' W) (C.ρ h '' W)) ∧ InjOn C.proj W ∧
      ∀ S ⊆ W, (C.U : Set E) ∩ C.proj ⁻¹' (C.proj '' S) = ⋃ g : H, C.ρ g '' S := by
  let := C.finite
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  let hc : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction C.ρ
  let : ContinuousSMul H E := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  let := TauCeti.properSMul_of_compactSpace H E
  have hk : stabilizer H z = ⊥ := by
    rw [stabilizer_eq_of_linearSliceAction C.ρ (fun _ _ ↦ rfl)]
    apply Subgroup.map_injective (H).subtype_injective
    rw [← C.orbitStabilizer_proj hz, hs, Subgroup.map_bot]
  obtain ⟨W, ho, hm, hu, hsep⟩ := ProperSMul.exists_slice H z (C.isOpen_U.mem_nhds hz)
  have he (g : H) (p : E) (hp : p ∈ W) (hg : g • p ∈ W) : g = 1 := by
    have h := hsep g p hp hg
    rwa [hk, Subgroup.mem_bot] at h
  refine ⟨W, ho, hm, hu, ?_, ?_, fun _ hS ↦ C.inter_preimage_image_proj (hS.trans hu)⟩
  · intro g h hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    change h • q = g • p at heq
    apply hne
    apply inv_mul_eq_one.mp
    apply he (g⁻¹ * h) q hq
    rwa [mul_smul, heq, inv_smul_smul]
  · intro p hp q hq heq
    obtain ⟨a, ha⟩ := orbitRel_apply.mp (Quotient.exact heq)
    obtain ⟨g, -, hg⟩ := (C.smul_eq_iff q (hu hq) p (hu hp) a).mp ha
    change g • q = p at hg
    rw [he g q hq (hg.symm ▸ hp), one_smul] at hg
    exact hg.symm

variable {x' : hw.circleLevel u hgen t} (D : hw.CircleQuotientChart u hgen t x')

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The common free orbits in the two chart images. -/
@[expose] def freeOverlap : Set Q :=
  C.V ∩ D.V ∩ {q | orbitStabilizer q = ⊥}

theorem freeOverlap_comm : C.freeOverlap D = D.freeOverlap C := by
  rw [freeOverlap, freeOverlap, inter_comm C.V D.V]

theorem isOpen_freeOverlap : IsOpen (C.freeOverlap D) := by
  let := C.finite
  have ho := isOpen_image_inter_orbitStabilizer_le C.ρ C.isOpenMap_proj
    (fun _ ↦ C.orbitStabilizer_proj) ⊥
  simp only [C.image_proj, le_bot_iff] at ho
  rw [freeOverlap, inter_right_comm]
  exact ho.inter D.isOpen_V

theorem isLindelof_freeOverlap : IsLindelof (C.freeOverlap D) := by
  have he : C.proj '' ((C.U : Set E) ∩ C.proj ⁻¹' (C.freeOverlap D)) = C.freeOverlap D := by
    rw [image_inter_preimage, C.image_proj]
    exact inter_eq_self_of_subset_right fun _ h ↦ h.1.1
  rw [← he]
  exact IsLindelof.of_coe.image_of_continuousOn (C.continuousOn_proj.mono inter_subset_left)

/-- Restricting to free orbits preserves the lifted integral of a function
that vanishes off the overlap in the transverse chart. -/
theorem setIntegral_freeOverlap_eq {f : E → ℂ}
    (h : ∀ z, z ∉ ((C.U : Set E) ∩ C.proj ⁻¹' D.V) → f z = 0) :
    (∫ z in (C.U : Set E) ∩ C.proj ⁻¹' (C.freeOverlap D), f z) = ∫ z, f z := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [C.ae_orbitStabilizer_proj_eq_bot] with z hz hn
  apply h z
  rintro ⟨hu, hd⟩
  have hc : C.proj z ∈ C.V := C.image_proj ▸ mem_image_of_mem _ hu
  exact hn ⟨hu, ⟨hc, hd⟩, hz hu⟩

open Filter
open scoped Topology

local notation "K" => (stabilizer Circle x'.val)

/-- Two continuous lifts of the same orbit projection differ near a free
point by a unique element of the target chart group. -/
theorem existsUnique_eventuallyEq_transition_action {A B : E → E} {z : E}
    (hs : orbitStabilizer (C.proj z) = ⊥) (hA : ContinuousAt A z) (hB : ContinuousAt B z)
    (he : ∀ᶠ p in 𝓝 z, A p ∈ D.U ∧ B p ∈ D.U ∧
      C.proj p = D.proj (A p) ∧ C.proj p = D.proj (B p)) :
    ∃! g : K, A =ᶠ[𝓝 z] fun p ↦ D.ρ g (B p) := by
  obtain ⟨ha, hb, ea, eb⟩ := he.self_of_nhds
  obtain ⟨a, ha'⟩ := orbitRel_apply.mp (Quotient.exact (ea.symm.trans eb))
  obtain ⟨g, -, hg⟩ := (D.smul_eq_iff (B z) hb (A z) ha a).mp ha'
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨W, ho, hm, -, -, hi, -⟩ :=
      D.exists_disjoint_translates_of_orbitStabilizer_eq_bot ha (by rwa [← ea])
    have hc := (D.ρ g).continuous.continuousAt.comp hB
    have hw : D.ρ g (B z) ∈ W := hg.symm ▸ hm
    filter_upwards [he, hA (ho.mem_nhds hm), hc (ho.mem_nhds hw)] with p hp ha' hb'
    apply hi ha' hb'
    refine (hp.2.2.1.symm.trans hp.2.2.2).trans ?_
    exact (Quotient.sound (orbitRel_apply.mpr
      ⟨g.val, (D.σ_equivariant (B p) hp.2.1 g).symm⟩)).symm
  · intro h hh
    obtain ⟨W, -, hm, -, hd, -⟩ :=
      D.exists_disjoint_translates_of_orbitStabilizer_eq_bot hb (by rwa [← eb])
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (show A z ∈ D.ρ h '' W from ⟨B z, hm, hh.eq_of_nhds.symm⟩)
      ⟨B z, hm, hg⟩

/-- The pullback value of an invariant form at a free point is independent
of the chosen lift, even when the two target points differ. -/
theorem pullback_eq_of_transition {A B : E → E} {z : E}
    (hs : orbitStabilizer (C.proj z) = ⊥) (hA : ContinuousAt A z) (hB : DifferentiableAt ℝ B z)
    (he : ∀ᶠ p in 𝓝 z, A p ∈ D.U ∧ B p ∈ D.U ∧
      C.proj p = D.proj (A p) ∧ C.proj p = D.proj (B p))
    {k : ℕ} {η : E → E [⋀^Fin k]→L[ℝ] ℂ}
    (hη : ∀ g : K, η (B z) = (η (D.ρ g (B z))).compContinuousLinearMap
      ((D.ρ g).restrictScalars ℝ)) :
    (η (A z)).compContinuousLinearMap (fderiv ℝ A z) =
      (η (B z)).compContinuousLinearMap (fderiv ℝ B z) := by
  obtain ⟨g, hg, -⟩ := C.existsUnique_eventuallyEq_transition_action D hs hA hB.continuousAt he
  have hd := ((((D.ρ g).hasFDerivAt.restrictScalars ℝ).comp z hB.hasFDerivAt).congr_of_eventuallyEq
    hg).fderiv
  rw [hd, hg.eq_of_nhds, hη g]
  rfl

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
