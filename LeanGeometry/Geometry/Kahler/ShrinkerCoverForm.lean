module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import TauCeti.Geometry.Manifold.Instances.Comap
import all TauCeti.Geometry.Manifold.Instances.Comap
import Mathlib.Tactic.FinCases

/-!
# Kähler data pulled back by a local homeomorphism

The pulled-back charts restrict the coordinate charts on the base. The closed
form, Ricci form and potential therefore have the same coordinate expressions
on the smaller chart targets.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ}

local notation "V" => (Fin n → ℂ)
local notation "FunR(" Z ")" => C^∞⟮𝓘(ℝ, V), Z; ℝ⟯

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] {p : Y → X} (hp : IsLocalHomeomorph p)

local notation "CY" => IsLocalHomeomorph.chartedSpaceComap (H := V) hp
local notation "C" => @Chart n Y _ CY

private theorem coverChart_eq (e : C) :
    let := CY
    ∃ y : Y, chartAt V y = e.val :=
  e.property

/-- A chart of the base whose coordinates are used in the lifted chart. -/
noncomputable def coverBaseChart (e : C) : Chart n X :=
  achart V (p (coverChart_eq hp e).choose)

private theorem coverBaseChart_spec (e : C) :
    let := CY
    ∃ y : Y, chartAt V y = e.val ∧ achart V (p y) = coverBaseChart hp e :=
  ⟨_, (coverChart_eq hp e).choose_spec, rfl⟩

/-- Every lifted coordinate point is in the corresponding base chart target. -/
theorem coverBaseChart_target (e : C) : e.val.target ⊆ (coverBaseChart hp e).val.target := by
  let := CY
  obtain ⟨y, he, hf⟩ := coverBaseChart_spec hp e
  rw [← he, ← hf, hp.chartAt_chartedSpaceComap, OpenPartialHomeomorph.trans_target]
  exact inter_subset_left

/-- On its source, a lifted chart only uses points in the base chart source. -/
theorem coverBaseChart_source (e : C) : MapsTo p e.val.source (coverBaseChart hp e).val.source := by
  let := CY
  obtain ⟨y, he, hf⟩ := coverBaseChart_spec hp e
  rw [← he, ← hf, hp.chartAt_chartedSpaceComap, OpenPartialHomeomorph.trans_source]
  intro a ha
  have ha' : (hp.localInverseAt y).symm a ∈ (chartAt V (p y)).source := ha.2
  rwa [hp.localInverseAt_symm] at ha'

/-- The lifted chart reads coordinates by first projecting onto the base. -/
theorem coverBaseChart_apply (e : C) (y : Y) :
    e.val y = (coverBaseChart hp e).val (p y) := by
  let := CY
  obtain ⟨x, he, hf⟩ := coverBaseChart_spec hp e
  rw [← he, ← hf]
  exact hp.chartAt_chartedSpaceComap_apply x y

/-- The inverse of a lifted chart projects onto the inverse of the base chart. -/
theorem coverBaseChart_symm_apply (e : C) {z : V} (hz : z ∈ e.val.target) :
    p (e.val.symm z) = (coverBaseChart hp e).val.symm z := by
  let := CY
  obtain ⟨y, he, hf⟩ := coverBaseChart_spec hp e
  rw [← he, hp.chartAt_chartedSpaceComap] at hz
  rw [← he, ← hf, hp.chartAt_chartedSpaceComap]
  exact hp.apply_localInverseAt_of_mem hz.2

private theorem coverChart_overlap (e q : C) {z : V}
    (hz : z ∈ e.val.target) (hq : e.val.symm z ∈ q.val.source) :
    (coverBaseChart hp e).val.symm z ∈ (coverBaseChart hp q).val.source ∧
      q.val ∘ e.val.symm =ᶠ[𝓝 z] (coverBaseChart hp q).val ∘ (coverBaseChart hp e).val.symm := by
  refine ⟨?_, ?_⟩
  · rw [← coverBaseChart_symm_apply hp e hz]
    exact coverBaseChart_source hp q hq
  · filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [Function.comp_apply, Function.comp_apply, coverBaseChart_apply hp q,
      coverBaseChart_symm_apply hp e hy]

private noncomputable def liftChartData {B : Type*} [Zero B]
    (b : Chart n X → V → B) (e : C) (z : V) : B := by
  classical
  exact if z ∈ e.val.target then b (coverBaseChart hp e) z else 0

private theorem liftChartData_eq {B : Type*} [Zero B]
    (b : Chart n X → V → B) (e : C) {z : V} (hz : z ∈ e.val.target) :
    liftChartData hp b e =ᶠ[𝓝 z] b (coverBaseChart hp e) := by
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  simp only [liftChartData, ite_eq_left hy]

private theorem liftChartData_closed (w : ↥(closedForms n X)) :
    let := CY
    liftChartData hp w.val ∈ closedForms n Y := by
  let := CY
  refine ⟨?_, ?_, ?_⟩
  · intro e z hz
    simp only [liftChartData, ite_eq_right hz]
  · intro e z hz
    have he := liftChartData_eq hp w.val e hz
    obtain ⟨hs, hd, hA⟩ := w.property.2.1 _ _ (coverBaseChart_target hp e hz)
    refine ⟨hs.congr_of_eventuallyEq he, he.extDeriv_eq.trans hd, ?_⟩
    rw [he.eq_of_nhds]
    exact hA
  · intro e q z hz hq u v
    obtain ⟨hq', he⟩ := coverChart_overlap hp e q hz hq
    rw [(liftChartData_eq hp w.val e hz).eq_of_nhds,
      (liftChartData_eq hp w.val q (q.val.map_source hq)).eq_of_nhds,
      show q.val (e.val.symm z) = (coverBaseChart hp q).val ((coverBaseChart hp e).val.symm z)
        from he.eq_of_nhds, he.fderiv_eq]
    exact w.property.2.2 _ _ _ (coverBaseChart_target hp e hz) hq' u v

/-- Pull back closed real `(1,1)`-forms using the charted space induced by `p`. -/
noncomputable def liftClosed :
    letI := CY
    ↥(closedForms n X) →ₗ[ℝ] ↥(closedForms n Y) := by
  letI := CY
  classical
  refine ⟨⟨fun w ↦ ⟨liftChartData hp w.val, liftChartData_closed hp w⟩, ?_⟩, ?_⟩
  · intro w b
    apply Subtype.ext
    funext e z
    by_cases hz : z ∈ e.val.target
    · simp only [Submodule.coe_add, Pi.add_apply, liftChartData, ite_eq_left hz]
    · simp only [Submodule.coe_add, Pi.add_apply, liftChartData, ite_eq_right hz, add_zero]
  · intro r w
    apply Subtype.ext
    funext e z
    by_cases hz : z ∈ e.val.target
    · simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, liftChartData, ite_eq_left hz]
    · simp only [Submodule.coe_smul, Pi.smul_apply, liftChartData, ite_eq_right hz, smul_zero]

/-- In the lifted chart, the form has the corresponding base coefficients. -/
theorem liftClosed_apply (w : ↥(closedForms n X)) (e : C) {z : V} (hz : z ∈ e.val.target) :
    (liftClosed hp w).val e z = w.val (coverBaseChart hp e) z :=
  (liftChartData_eq hp w.val e hz).eq_of_nhds

/-- Any base chart inducing the lifted coordinates gives the same coefficients. -/
theorem liftClosed_apply_of_chart (w : ↥(closedForms n X)) (e : C) (q : Chart n X)
    (ht : e.val.target ⊆ q.val.target)
    (heq : EqOn (p ∘ e.val.symm) q.val.symm e.val.target) {z : V} (hz : z ∈ e.val.target) :
    (liftClosed hp w).val e z = w.val q z := by
  have hx : (coverBaseChart hp e).val.symm z ∈ q.val.source := by
    rw [← coverBaseChart_symm_apply hp e hz, show p (e.val.symm z) = q.val.symm z from heq hz]
    exact q.val.map_target (ht hz)
  have he : q.val ∘ (coverBaseChart hp e).val.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    change q.val ((coverBaseChart hp e).val.symm y) = y
    rw [← coverBaseChart_symm_apply hp e hy, show p (e.val.symm y) = q.val.symm y from heq hy,
      q.val.right_inv (ht hy)]
  rw [liftClosed_apply hp w e hz]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, w.property.2.2 _ q z (coverBaseChart_target hp e hz) hx,
    he.fderiv_eq (𝕜 := ℂ), fderiv_id,
    show q.val ((coverBaseChart hp e).val.symm z) = z from he.eq_of_nhds]
  rfl

/-- The preferred lifted chart uses the preferred coefficients at its projection. -/
theorem liftClosed_apply_achart (w : ↥(closedForms n X)) (y : Y) :
    let := CY
    ∀ {z : V}, z ∈ (chartAt V y).target →
      (liftClosed hp w).val (achart V y) z = w.val (achart V (p y)) z := by
  let := CY
  dsimp only
  intro z hz
  apply liftClosed_apply_of_chart hp w (achart V y) (achart V (p y)) _ _ hz
  · intro x hx
    change x ∈ (chartAt V y).target at hx
    rw [hp.chartAt_chartedSpaceComap] at hx
    exact hx.1
  · intro x hx
    change x ∈ (chartAt V y).target at hx
    rw [hp.chartAt_chartedSpaceComap] at hx
    change p ((chartAt V y).symm x) = (chartAt V (p y)).symm x
    rw [hp.chartAt_chartedSpaceComap]
    exact hp.apply_localInverseAt_of_mem hx.2

/-- Pullback preserves strict positivity in the induced charts. -/
theorem positive_liftClosed {w : ↥(closedForms n X)} (hw : IsPositiveForm w) :
    let := CY
    IsPositiveForm (liftClosed hp w) := by
  let := CY
  dsimp only
  intro e z hz v hv
  rw [liftClosed_apply hp w e hz]
  exact hw _ _ (coverBaseChart_target hp e hz) v hv

/-- Lift the smooth scalar potential by composition with `p`. -/
@[expose] noncomputable def liftPotential (f : FunR(X)) :
    letI := CY
    FunR(Y) := by
  letI := CY
  exact ⟨f ∘ p, f.contMDiff.comp hp.contMDiff_chartedSpaceComap⟩

theorem liftPotential_apply (f : FunR(X)) (y : Y) :
    liftPotential hp f y = f (p y) :=
  rfl

private theorem liftPotential_eventuallyEq (f : FunR(X)) (e : C) {z : V}
    (hz : z ∈ e.val.target) :
    liftPotential hp f ∘ e.val.symm =ᶠ[𝓝 z] f ∘ (coverBaseChart hp e).val.symm := by
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  rw [Function.comp_apply, Function.comp_apply, liftPotential_apply,
    coverBaseChart_symm_apply hp e hy]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The form `ddᶜf` pulls back to `ddᶜ(f ∘ p)`. -/
theorem ddC_liftPotential (f : FunR(X)) :
    let := CY
    let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
    ddC n Y (liftPotential hp f) = liftClosed hp (ddC n X f) := by
  let := CY
  let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
  apply closedForm_ext
  intro e z hz
  rw [ddC_apply _ e hz, liftClosed_apply hp _ e hz,
    ddC_apply _ _ (coverBaseChart_target hp e hz)]
  exact localDDC_congr (liftPotential_eventuallyEq hp f e hz)

/-- The Ricci form of the lifted metric equals the lift of the original Ricci form. -/
theorem ricci_liftClosed {w : ↥(closedForms n X)} (hw : IsPositiveForm w) :
    let := CY
    let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
    (positive_liftClosed hp hw).ricci = liftClosed hp hw.ricci := by
  let := CY
  let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
  apply closedForm_ext
  intro e z hz
  rw [(positive_liftClosed hp hw).ricci_apply e hz, liftClosed_apply hp _ e hz,
    hw.ricci_apply _ (coverBaseChart_target hp e hz)]
  apply congrArg Neg.neg
  apply localDDC_congr
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  simp only [metricMatrix, liftClosed_apply hp w e hy]

/-- The gradient of the lifted potential agrees in coordinates with the base gradient. -/
theorem chartGradient_liftPotential {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (f : FunR(X)) (e : C) {z : V} (hz : z ∈ e.val.target) :
    let := CY
    let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
    (positive_liftClosed hp hw).chartGradient (liftPotential hp f) e z =
      hw.chartGradient f (coverBaseChart hp e) z := by
  let := CY
  let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
  have hd : (globalDC n Y (liftPotential hp f)).val e z =
      (globalDC n X f).val (coverBaseChart hp e) z := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [globalDC_apply _ e hz, globalDC_apply _ _ (coverBaseChart_target hp e hz),
      (liftPotential_eventuallyEq hp f e hz).fderiv_eq]
  simp only [IsPositiveForm.chartGradient, hd, liftClosed_apply hp w e hz]

/-- Holomorphicity of the gradient passes to the lift. -/
theorem holomorphic_liftPotential {w : ↥(closedForms n X)} (hw : IsPositiveForm w)
    (f : FunR(X))
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    let := CY
    let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
    ∀ (e : C) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((positive_liftClosed hp hw).chartGradient (liftPotential hp f) e) z := by
  let := CY
  let := hp.isManifold_chartedSpaceComap (I := 𝓘(ℂ, V)) (n := ω)
  dsimp only
  intro e z hz
  exact (h _ z (coverBaseChart_target hp e hz)).congr_of_eventuallyEq
    ((e.val.open_target.eventually_mem hz).mono fun _ hy ↦ chartGradient_liftPotential hp hw f e hy)

end LeanGeometry.Kahler
