module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRamificationOverlap
import LeanGeometry.Bridges.Kahler.LogUnitWeakHessian

/-! # The ramification density ratio on the full overlap

The quotient of the two densities away from the divisor extends uniquely
to a continuous positive function. The extensions satisfy the cocycle law.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter MulAction Set MeasureTheory
open scoped Manifold ContDiff Topology ComplexOrder

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

variable [T2Space X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])

include hh hp

/-- The density is nonzero on a dense subset of the ordinary orbit chart. -/
theorem subset_closure_ramificationDensity_ne_zero :
    C.V ⊆ closure {q | C.ramificationDensity q ≠ 0} := by
  rw [← C.image_proj]
  rintro _ ⟨z, hz, rfl⟩
  have hπ := C.continuousOn_proj.continuousAt (C.isOpen_U.mem_nhds hz)
  exact hπ.continuousWithinAt.mem_closure
    (C.subset_closure_ramificationDensity_proj_ne_zero hh hp hz) (fun _ ha ↦ ha)

/-- Continuous multipliers agreeing after multiplication by the density
agree throughout any open subset of the orbit chart. -/
theorem eqOn_of_mul_ramificationDensity_eq {U : Set Q} {H G : Q → ℝ}
    (ho : IsOpen U) (hs : U ⊆ C.V) (hh' : ContinuousOn H U) (hg : ContinuousOn G U)
    (he : ∀ q ∈ U, H q * C.ramificationDensity q = G q * C.ramificationDensity q) :
    Set.EqOn H G U := by
  have h : EqOn H G (U ∩ {q | C.ramificationDensity q ≠ 0}) :=
    fun q hq ↦ mul_right_cancel₀ hq.2 (he q hq.1)
  refine h.of_subset_closure hh' hg inter_subset_left ?_
  exact fun _ hq ↦ ho.inter_closure
    ⟨hq, C.subset_closure_ramificationDensity_ne_zero hh hp (hs hq)⟩

/-- The quotient of two densities, continued through the branch locus.
Only the values on the intersection of the two orbit charts are used. -/
noncomputable def ramificationRatio (q : Q) : ℝ :=
  limUnder (𝓝[{p | C.ramificationDensity p ≠ 0}] q)
    (fun p ↦ D.ramificationDensity p / C.ramificationDensity p)

private theorem ramificationRatio_eq {H : Q → ℝ} {q : Q} (hq : q ∈ C.V)
    (hc : ContinuousAt H q)
    (hm : ∀ᶠ p in 𝓝 q, D.ramificationDensity p = H p * C.ramificationDensity p) :
    C.ramificationRatio D q = H q := by
  let S := {p | C.ramificationDensity p ≠ 0}
  have : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (C.subset_closure_ramificationDensity_ne_zero hh hp hq)
  have h : Tendsto (fun p ↦ D.ramificationDensity p / C.ramificationDensity p)
      (𝓝[S] q) (𝓝 (H q)) := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with p he hn
    rw [he, mul_div_cancel_right₀ _ (show C.ramificationDensity p ≠ 0 from hn)]
  exact h.limUnder_eq

/-- The ratio agrees locally with the squared modulus of a holomorphic
unit after lifting to the first chart. -/
theorem exists_ramificationRatio_proj {z : E} (hz : z ∈ C.U) (hd : C.proj z ∈ D.V) :
    ∃ k : E → ℂ, AnalyticAt ℂ k z ∧ k z ≠ 0 ∧
      ∀ᶠ a in 𝓝 z, C.ramificationRatio D (C.proj a) = Complex.normSq (k a) := by
  rw [← D.image_proj] at hd
  obtain ⟨b, hb, he⟩ := hd
  obtain ⟨A, k, W, H, -, -, ho, hw', hi, hc, hmul, hl⟩ :=
    C.exists_ramificationDensity_transition D hh hp hz hb he.symm
  refine ⟨k, (hl _ hw').2.2.2.1, (hl _ hw').2.2.2.2.1, ?_⟩
  filter_upwards [ho.eventually_mem hw'] with a ha
  have hm := hi.mem_nhds (mem_image_of_mem C.proj ha)
  have hq : C.proj a ∈ C.V := C.image_proj ▸ mem_image_of_mem _ (hl a ha).1
  exact (C.ramificationRatio_eq D hh hp hq (hc.continuousAt hm)
    (Filter.eventually_of_mem hm fun _ h ↦ (hmul _ h).2)).trans (hl a ha).2.2.2.2.2

/-- Continuity and the change of density hold on the entire overlap. -/
theorem ramificationRatio_spec :
    ContinuousOn (C.ramificationRatio D) (C.V ∩ D.V) ∧
    ∀ q ∈ C.V ∩ D.V, 0 < C.ramificationRatio D q ∧
      D.ramificationDensity q = C.ramificationRatio D q * C.ramificationDensity q := by
  suffices ∀ q ∈ C.V ∩ D.V, ContinuousAt (C.ramificationRatio D) q ∧
      0 < C.ramificationRatio D q ∧
      D.ramificationDensity q = C.ramificationRatio D q * C.ramificationDensity q from
    ⟨fun p hp ↦ (this p hp).1.continuousWithinAt, fun p hp ↦ (this p hp).2⟩
  rintro q ⟨hC, hD⟩
  obtain ⟨z, hz, he⟩ := (show q ∈ C.proj '' (C.U : Set (Fin (m + 2 - 1) → ℂ)) by
    rw [C.image_proj]
    exact hC)
  obtain ⟨v, hv, he'⟩ := (show q ∈ D.proj '' (D.U : Set (Fin (m + 2 - 1) → ℂ)) by
    rw [D.image_proj]
    exact hD)
  obtain ⟨_, _, W, H, -, -, -, hw', hi, hc, hmul, -⟩ :=
    C.exists_ramificationDensity_transition D hh hp hz hv (he.trans he'.symm)
  have hq : q ∈ C.proj '' W := ⟨z, hw', he⟩
  have hloc : C.ramificationRatio D =ᶠ[𝓝 q] H := by
    filter_upwards [C.isOpen_V.eventually_mem hC, hi.eventually_mem hq] with p hp' h
    exact C.ramificationRatio_eq D hh hp hp' (hc.continuousAt (hi.mem_nhds h))
      (Filter.eventually_of_mem (hi.mem_nhds h) fun _ h' ↦ (hmul _ h').2)
  refine ⟨(hc.continuousAt (hi.mem_nhds hq)).congr hloc.symm, ?_⟩
  rw [hloc.eq_of_nhds]
  exact hmul q hq

/-- The factors compose also at points where all three densities vanish. -/
theorem ramificationRatio_cocycle {x'' : hw.circleLevel u hgen t}
    (F : hw.CircleQuotientChart u hgen t x'') :
    EqOn (fun q ↦ D.ramificationRatio F q * C.ramificationRatio D q)
      (C.ramificationRatio F) (C.V ∩ D.V ∩ F.V) := by
  obtain ⟨hCD, eCD⟩ := C.ramificationRatio_spec D hh hp
  obtain ⟨hDF, eDF⟩ := D.ramificationRatio_spec F hh hp
  obtain ⟨hCF, eCF⟩ := C.ramificationRatio_spec F hh hp
  have hDF' : ContinuousOn (D.ramificationRatio F) (C.V ∩ D.V ∩ F.V) :=
    hDF.mono fun _ h ↦ ⟨h.1.2, h.2⟩
  refine C.eqOn_of_mul_ramificationDensity_eq hh hp
    ((C.isOpen_V.inter D.isOpen_V).inter F.isOpen_V) (fun _ h ↦ h.1.1)
    (hDF'.mul (hCD.mono inter_subset_left))
    (hCF.mono fun _ h ↦ ⟨h.1.1, h.2⟩) ?_
  rintro q ⟨⟨hc, hd⟩, hf⟩
  rw [mul_assoc, ← (eCD q ⟨hc, hd⟩).2, ← (eDF q ⟨hd, hf⟩).2, (eCF q ⟨hc, hf⟩).2]

/-- A test can meet several local neighborhoods of the overlap. Its two
logarithmic pairings agree on the same uniformizing chart. -/
theorem integral_log_ramificationDensity_eq_on_overlap {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (C.U : Set (Fin (m + 2 - 1) → ℂ)))
    (hm : MapsTo C.proj (tsupport φ) D.V) (v r : E) :
    Integrable (fun a ↦ Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
    Integrable (fun a ↦ Real.log (D.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) ∧
    (∫ a, Real.log (D.ramificationDensity (C.proj a)) * localDDC φ a ![v,r]) =
      ∫ a, Real.log (C.ramificationDensity (C.proj a)) * localDDC φ a ![v,r] := by
  let := C.finite
  let B := ramificationCoordinates C.ρ C.injective
  let R : E → ℝ := fun a ↦ Real.log (C.ramificationRatio D (C.proj a))
  have hi := (C.integral_log_ramificationDensity_proj_mul_localDDC hh hp hφ hc hs v r).1
  refine ⟨hi, integral_mul_localDDC_eq_of_ae_locally_log_normSq (u := R) hφ hc ?_ ?_ v r hi⟩
  · intro a ha
    obtain ⟨k, hk, hn, he⟩ := C.exists_ramificationRatio_proj D hh hp (hs ha) (hm ha)
    exact ⟨k, hk, hn, he.mono fun _ h ↦ congrArg Real.log h⟩
  · filter_upwards [ae_ramificationProduct_ne_zero C.ρ B] with a hn
    intro ha
    have hne : C.ramificationDensity (C.proj a) ≠ 0 := by
      intro h
      exact hn ((ramificationProduct_eq_zero_iff C.ρ B a).mpr
        ((C.ramificationDensity_proj_eq_zero_iff hh hp (hs ha)).mp h))
    have hq : C.proj a ∈ C.V := C.image_proj ▸ mem_image_of_mem _ (hs ha)
    obtain ⟨hpos, heq⟩ := (C.ramificationRatio_spec D hh hp).2 _ ⟨hq, hm ha⟩
    rw [heq, Real.log_mul hpos.ne' hne, add_comm]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
