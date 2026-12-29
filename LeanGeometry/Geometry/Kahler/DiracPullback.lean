module

public import LeanGeometry.Geometry.Kahler.DiracSection
import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Pullback of polyvectors by a biholomorphism

The components at a point are obtained by applying the differential of the
inverse map to the components at its image. The chain rule gives independence
of the target chart and compatibility on source overlaps. No invariance of
the metric or potential is required here.
-/

public section
namespace LeanGeometry.Kahler.PolySection
noncomputable section

open KAWA Matrix Exterior Filter IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

local notation "V(" n ")" => (Fin n → ℂ)
local notation "W(" n ")" => (Finset (Fin n) → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)} {hw : IsPositiveForm w}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {E D : X ≃ₜ X} {z : V(n)}

private def jac (F : X → X) (e q : Chart n X) (z : V(n)) : M n :=
  LinearMap.toMatrix' (fderiv ℂ (q.val ∘ F ∘ e.val.symm) z).toLinearMap

private theorem chart_map {F : X → X} (hF : ContMDiff I(n) I(n) ω F) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : F (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ F ∘ e.val.symm) z := by
  have he := subset_maximalAtlas (I := I(n)) (n := ω) e.property
  have he' := subset_maximalAtlas (I := I(n)) (n := ω) q.property
  exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he' hq).comp z
    ((hF _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)))

private theorem jac_comp {F G : X → X} (hF : ContMDiff I(n) I(n) ω F)
    (hG : ContMDiff I(n) I(n) ω G) (e q r : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : F x ∈ q.val.source) (hr : G (F x) ∈ r.val.source) :
    jac (G ∘ F) e r (e.val x) = jac G q r (q.val (F x)) * jac F e q (e.val x) := by
  let A := q.val ∘ F ∘ e.val.symm
  let B := r.val ∘ G ∘ q.val.symm
  have hA : DifferentiableAt ℂ A (e.val x) :=
    (chart_map hF e q (e.val.map_source he) (by rwa [e.val.left_inv he])).differentiableAt
      (by simp)
  have ha : A (e.val x) = q.val (F x) := by simp only [A, Function.comp_apply, e.val.left_inv he]
  have hB : DifferentiableAt ℂ B (A (e.val x)) := by
    rw [ha]
    exact (chart_map hG q r (q.val.map_source hq) (by rwa [q.val.left_inv hq])).differentiableAt
      (by simp)
  have hc : ContinuousAt (F ∘ e.val.symm) (e.val x) :=
    hF.continuous.continuousAt.comp (e.val.continuousAt_symm (e.val.map_source he))
  have heq : r.val ∘ (G ∘ F) ∘ e.val.symm =ᶠ[𝓝 (e.val x)] B ∘ A := by
    have ht : (F ∘ e.val.symm) (e.val x) ∈ q.val.source := by
      rwa [Function.comp_apply, e.val.left_inv he]
    filter_upwards [hc.eventually (q.val.open_source.eventually_mem ht)] with y hy
    exact congrArg (r.val ∘ G) (q.val.left_inv hy).symm
  unfold jac
  rw [heq.fderiv_eq, fderiv_comp _ hB hA, ha]
  exact LinearMap.toMatrix'_comp _ _

omit [IsManifold I(n) ω X] in
private theorem jac_id (e : Chart n X) (hz : z ∈ e.val.target) : jac id e e z = 1 := by
  have he : e.val ∘ id ∘ e.val.symm =ᶠ[𝓝 z] id :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ e.val.right_inv hy
  rw [jac, he.fderiv_eq, fderiv_id]
  exact LinearMap.toMatrix'_id

private theorem jac_smooth {F : X → X} (hF : ContMDiff I(n) I(n) ω F) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : F (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℝ ∞ (jac F e q) z := by
  have hd' := (chart_map hF e q hz hq).fderiv_right (m := ω) (by simp)
  suffices h : ContDiffAt ℂ ω (jac F e q) z from (h.restrict_scalars ℝ).of_le (by simp)
  exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦
    contDiffAt_pi.mp (hd'.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

private def raw (E : X ≃ₜ X) (u : PolySection hw f) (e : Chart n X) (z : V(n)) : W(n) := by
  classical
  exact if z ∈ e.val.target then
    let y := E (e.val.symm z)
    let q := achart V(n) y
    lift (jac E.symm q e (q.val y)) *ᵥ u.coeff q (q.val y)
  else 0

private theorem raw_eq (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f)
    (e q : Chart n X) (hz : z ∈ e.val.target) (hq : E (e.val.symm z) ∈ q.val.source) :
    let y := E (e.val.symm z)
    raw E u e z = lift (jac E.symm q e (q.val y)) *ᵥ u.coeff q (q.val y) := by
  intro y
  let r := achart V(n) y
  have hr : y ∈ r.val.source := mem_chart_source _ _
  have he : E.symm (id y) ∈ e.val.source := by
    rw [id_eq, show E.symm y = e.val.symm z from E.symm_apply_apply _]
    exact e.val.map_target hz
  have hc : u.coeff r (r.val y) = lift (jac id q r (q.val y)) *ᵥ u.coeff q (q.val y) := by
    have h := u.change q r (q.val.map_source hq) (by rw [q.val.left_inv hq]; exact hr)
    rw [q.val.left_inv hq] at h
    exact h
  rw [raw, ite_eq_left hz]
  change lift (jac E.symm r e (r.val y)) *ᵥ u.coeff r (r.val y) = _
  rw [hc, mulVec_mulVec, ← lift_mul]
  exact congrArg (fun A ↦ lift A *ᵥ u.coeff q (q.val y))
    (jac_comp contMDiff_id hEi q r e hq hr he).symm

private theorem raw_smooth (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f) (e : Chart n X)
    (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ (raw E u e) z := by
  let q := achart V(n) (E (e.val.symm z))
  let H := q.val ∘ E ∘ e.val.symm
  have hq : E (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  have he : E.symm (q.val.symm (H z)) ∈ e.val.source := by
    simp only [H, Function.comp_apply, q.val.left_inv hq, E.symm_apply_apply]
    exact e.val.map_target hz
  have hH : ContDiffAt ℝ ∞ H z :=
    ((chart_map hE e q hz hq).restrict_scalars ℝ).of_le (by simp)
  have hJ : ContDiffAt ℝ ∞ (jac E.symm q e ∘ H) z :=
    (jac_smooth hEi q e (q.val.map_source hq) he).comp z hH
  have hA : ContDiffAt ℝ ∞ (fun y ↦ lift (jac E.symm q e (H y))) z :=
    (contDiff_lift n).contDiffAt.comp z hJ
  have hu := (u.smooth q (q.val.map_source hq)).comp z hH
  have hc : ContDiffAt ℝ ∞ (fun y ↦ lift (jac E.symm q e (H y)) *ᵥ u.coeff q (H y)) z := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    simp only [mulVec, dotProduct]
    refine ContDiffAt.sum fun j _ ↦ ?_
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp hA i) j).mul (contDiffAt_pi.mp hu j)
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.val.open_target.eventually_mem hz,
    (E.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy hyq
  exact raw_eq hEi u e q hy hyq

private theorem raw_mem (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f) :
    raw E u ∈ polyvectorFields n X := by
  refine ⟨fun e z hz ↦ ?_, fun e _ hz ↦ raw_smooth hE hEi u e hz, fun e r z hz hr ↦ ?_⟩
  · rw [raw, ite_eq_right hz]
  let y := E (e.val.symm z)
  let q := achart V(n) y
  have hq : y ∈ q.val.source := mem_chart_source _ _
  have he : E.symm y ∈ e.val.source := (E.symm_apply_apply _).symm ▸ e.val.map_target hz
  have hr' : id (E.symm y) ∈ r.val.source := by
    rw [id_eq, show E.symm y = e.val.symm z from E.symm_apply_apply _]
    exact hr
  have hj := jac_comp hEi contMDiff_id q e r hq he hr'
  rw [show E.symm y = e.val.symm z from E.symm_apply_apply _, e.val.right_inv hz] at hj
  have hq' : E (r.val.symm (r.val (e.val.symm z))) ∈ q.val.source := by
    rw [r.val.left_inv hr]
    exact hq
  rw [raw_eq hEi u r q (r.val.map_source hr) hq', r.val.left_inv hr, raw_eq hEi u e q hz hq,
    mulVec_mulVec, ← lift_mul]
  exact congrArg (fun A ↦ lift A *ᵥ u.coeff q (q.val y)) hj

/-- Pullback by the inverse differential of a biholomorphic automorphism. -/
def pullback (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (E : X ≃ₜ X) (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    Module.End ℂ (PolySection hw f) where
  toFun u := ofCoeff hw f (raw E u) (raw_mem hE hEi u)
  map_add' u v := by
    refine ext fun e z hz ↦ ?_
    simp only [coeff_ofCoeff, coeff_add, Pi.add_apply, raw, ite_eq_left hz, mulVec_add]
  map_smul' c u := by
    refine ext fun e z hz ↦ ?_
    simp only [coeff_ofCoeff, coeff_smul, Pi.smul_apply, raw, ite_eq_left hz, mulVec_smul,
      RingHom.id_apply]

/-- Evaluate the pullback using any chart containing the image. -/
theorem pullback_coeff (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : E (e.val.symm z) ∈ q.val.source) :
    let y := q.val (E (e.val.symm z))
    let K := LinearMap.toMatrix' (fderiv ℂ (e.val ∘ E.symm ∘ q.val.symm) y).toLinearMap
    (pullback hw f E hE hEi u).coeff e z = lift K *ᵥ u.coeff q y :=
  raw_eq hEi u e q hz hq

/-- Applying the forward differential recovers the value at the image point. -/
theorem lift_mulVec_pullback_coeff (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : PolySection hw f) (e q : Chart n X)
    (hz : z ∈ e.val.target) (hq : E (e.val.symm z) ∈ q.val.source) :
    let H := q.val ∘ E ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ H z).toLinearMap
    lift J *ᵥ (pullback hw f E hE hEi u).coeff e z = u.coeff q (H z) := by
  intro H J
  have he : E.symm (E (e.val.symm z)) ∈ e.val.source := by
    rw [E.symm_apply_apply]
    exact e.val.map_target hz
  have hq' : E (E.symm (E (e.val.symm z))) ∈ q.val.source := by
    rwa [E.apply_symm_apply]
  have hj := jac_comp hEi hE q e q hq he hq'
  rw [show ⇑E ∘ ⇑E.symm = id from funext E.apply_symm_apply,
    jac_id q (q.val.map_source hq), E.symm_apply_apply, e.val.right_inv hz] at hj
  rw [pullback_coeff hE hEi u e q hz hq, mulVec_mulVec, ← lift_mul]
  change lift (jac E e q z * jac E.symm q e (H z)) *ᵥ u.coeff q (H z) = _
  rw [show jac E e q z * jac E.symm q e (H z) = 1 from hj.symm, lift_one, one_mulVec]

/-- Pullback by the identity is the identity. -/
theorem pullback_one (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) :
    pullback hw f 1 contMDiff_id contMDiff_id = 1 := by
  apply LinearMap.ext
  intro u
  refine ext fun e z hz ↦ ?_
  have h := lift_mulVec_pullback_coeff (E := 1) contMDiff_id contMDiff_id u e e hz
    (e.val.map_target hz)
  change lift (jac id e e z) *ᵥ (pullback hw f 1 contMDiff_id contMDiff_id u).coeff e z =
    u.coeff e (e.val (e.val.symm z)) at h
  rwa [jac_id e hz, lift_one, one_mulVec, e.val.right_inv hz] at h

/-- Pullback reverses composition. -/
theorem pullback_mul (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hD : ContMDiff I(n) I(n) ω D) (hDi : ContMDiff I(n) I(n) ω D.symm) :
    pullback hw f (E * D) (hE.comp hD) (hDi.comp hEi) =
      pullback hw f D hD hDi * pullback hw f E hE hEi := by
  apply LinearMap.ext
  intro u
  refine ext fun e z hz ↦ ?_
  let x := e.val.symm z
  let q := achart V(n) (D x)
  let r := achart V(n) (E (D x))
  have hq : D x ∈ q.val.source := mem_chart_source _ _
  have hr : E (D x) ∈ r.val.source := mem_chart_source _ _
  have hq' : E.symm (E (D x)) ∈ q.val.source := by rwa [E.symm_apply_apply]
  have he : D.symm (E.symm (E (D x))) ∈ e.val.source := by
    rw [E.symm_apply_apply, D.symm_apply_apply]
    exact e.val.map_target hz
  have hj := jac_comp hEi hDi r q e hr hq' he
  rw [E.symm_apply_apply] at hj
  have hr' : E (q.val.symm (q.val (D (e.val.symm z)))) ∈ r.val.source := by
    rw [q.val.left_inv hq]
    exact hr
  erw [mul_apply_eq_comp, pullback_coeff (E := E * D) (hE.comp hD) (hDi.comp hEi) u e r hz hr,
    pullback_coeff hD hDi _ e q hz hq, pullback_coeff hE hEi u q r (q.val.map_source hq) hr',
    q.val.left_inv hq, mulVec_mulVec, ← lift_mul]
  exact congrArg (fun A ↦ lift A *ᵥ u.coeff r (r.val (E (D x)))) hj

/-- Powers of a pullback act by the corresponding iterated biholomorphisms. -/
theorem pullback_pow (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) (p : ℕ)
    (hp : ContMDiff I(n) I(n) ω (E ^ p)) (hpi : ContMDiff I(n) I(n) ω (E ^ p).symm) :
    pullback hw f E hE hEi ^ p = pullback hw f (E ^ p) hp hpi := by
  have hd (k : ℕ) : ContMDiff I(n) I(n) ω (E ^ k) ∧ ContMDiff I(n) I(n) ω (E ^ k).symm := by
    induction k with
    | zero => rw [pow_zero]; exact ⟨contMDiff_id, contMDiff_id⟩
    | succ k ih =>
      rw [pow_succ]
      exact ⟨ih.1.comp hE, hEi.comp ih.2⟩
  induction p with
  | zero =>
    rw [pow_zero]
    exact (pullback_one hw f).symm
  | succ p ih =>
    rw [pow_succ', ih (hd p).1 (hd p).2]
    exact (pullback_mul hw f (hd p).1 (hd p).2 hE hEi).symm

/-- In particular the pullback has period dividing every period of the map. -/
theorem pullback_pow_eq_one (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) {p : ℕ}
    (hp : E ^ p = 1) : pullback hw f E hE hEi ^ p = 1 := by
  have hd : ContMDiff I(n) I(n) ω (E ^ p) := by rw [hp]; exact contMDiff_id
  have hi : ContMDiff I(n) I(n) ω (E ^ p).symm := by rw [hp]; exact contMDiff_id
  rw [pullback_pow hw f hE hEi p hd hi]
  generalize E ^ p = D at hp hd hi ⊢
  subst D
  exact pullback_one hw f

/-- Pullback preserves the parity of polyvector fields. -/
theorem pullback_mem_grade (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) {b : ℕ} {u : PolySection hw f}
    (hu : u ∈ grade hw f b) : pullback hw f E hE hEi u ∈ grade hw f b := by
  intro e z hz I hI
  let q := achart V(n) (E (e.val.symm z))
  have hq : E (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  rw [pullback_coeff hE hEi u e q hz hq, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  by_cases h : I.card = J.card
  · rw [hu q _ (q.val.map_source hq) J (by rwa [← h]), mul_zero]
  rw [lift_apply_of_card_ne _ h, zero_mul]

/-- Pullback on either parity subspace. -/
@[expose] def pullbackGrade (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (b : ℕ) (E : X ≃ₜ X) (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) :
    Module.End ℂ ↥(grade hw f b) :=
  (pullback hw f E hE hEi).restrict fun _ hu ↦ pullback_mem_grade hE hEi hu

@[simp] theorem pullbackGrade_apply (b : ℕ) (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (u : ↥(grade hw f b)) :
    (pullbackGrade hw f b E hE hEi u).val = pullback hw f E hE hEi u.val := rfl

theorem pullbackGrade_pow_apply (b : ℕ) (hE : ContMDiff I(n) I(n) ω E)
    (hEi : ContMDiff I(n) I(n) ω E.symm) (p : ℕ) (u : ↥(grade hw f b)) :
    ((pullbackGrade hw f b E hE hEi ^ p) u).val = (pullback hw f E hE hEi ^ p) u.val := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, pullbackGrade_apply, ih]

theorem pullbackGrade_pow_eq_one (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯)
    (b : ℕ) (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm) {p : ℕ}
    (hp : E ^ p = 1) : pullbackGrade hw f b E hE hEi ^ p = 1 := by
  refine LinearMap.ext fun u ↦ Subtype.ext ?_
  rw [pullbackGrade_pow_apply, pullback_pow_eq_one hw f hE hEi hp]
  rfl

end
end LeanGeometry.Kahler.PolySection
