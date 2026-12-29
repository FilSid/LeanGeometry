module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberRicci
public import LeanGeometry.Geometry.Kahler.RicciShrinker

/-! # The Kähler form induced on a submersion fiber -/

public section
namespace KAWA

open Set Filter Function IsManifold LeanGeometry.Kahler
open scoped ContDiff Manifold Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n m d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace V(n) X] [ChartedSpace V(m) Y] [IsManifold I(n) ω X]
  {f : X → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}


/-- Local expression of the fiber inclusion in an ambient chart is analytic
and has injective complex derivative. -/
theorem fiber_inclusion_chart (z : OpenPartialHomeomorph X V(n))
    (u : OpenPartialHomeomorph {p // f p = y} V(d)) (h : IsFiberSlice f y P z u)
    (g : Chart n X) {v : V(d)} (hv : v ∈ u.target) (hg : (u.symm v).val ∈ g.val.source) :
    ContDiffAt ℂ ω (fun t ↦ g.val (u.symm t).val) v ∧
      Injective (fderiv ℂ (fun t ↦ g.val (u.symm t).val) v) := by
  let ι : V(d) → X := fun t ↦ (u.symm t).val
  let L : V(d) → V(n) := fun t ↦ P.symm (chartAt V(m) y y, t)
  let F := g.val ∘ ι
  let G : V(n) → V(d) := fun t ↦ (P (z (g.val.symm t))).2
  have hi : ContinuousAt ι v := continuous_subtype_val.continuousAt.comp (u.continuousAt_symm hv)
  have hx : ι v ∈ z.source := (h.2.2.1 _).mp (u.map_target hv)
  have heq : z ∘ ι =ᶠ[𝓝 v] L := by
    filter_upwards [u.open_target.eventually_mem hv] with t ht
    have ht' := fiber_slice_value h (u.map_target ht)
    rw [u.right_inv ht] at ht'
    change z (u.symm t).val = P.symm (chartAt V(m) y y, t)
    exact (P.symm_apply_apply _).symm.trans (congrArg P.symm ht')
  have ha : ContDiffAt ℂ ω (z ∘ ι) v := by
    apply ContDiffAt.congr_of_eventuallyEq _ heq
    exact P.symm.contDiff.contDiffAt.comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hF : ContDiffAt ℂ ω F v := by
    have hc := analytic_maximal_transition h.1 (subset_maximalAtlas g.property) hx hg
    have hevent : F =ᶠ[𝓝 v] (g.val ∘ z.symm) ∘ (z ∘ ι) := by
      filter_upwards [hi.eventually (z.open_source.eventually_mem hx)] with t ht
      simp only [F, Function.comp_apply, z.left_inv ht]
    exact (hc.comp v ha).congr_of_eventuallyEq hevent
  have hG : ContDiffAt ℂ ω G (F v) :=
    (P.contDiff.contDiffAt.comp _ (analytic_maximal_transition
      (subset_maximalAtlas g.property) h.1 hg hx)).snd
  have hGF : G ∘ F =ᶠ[𝓝 v] id := by
    filter_upwards [u.open_target.eventually_mem hv,
      hi.eventually (g.val.open_source.eventually_mem hg)] with t ht ht'
    change (P (z (g.val.symm (g.val (ι t))))).2 = t
    rw [g.val.left_inv ht', ← h.2.2.2 _ (u.map_target ht), u.right_inv ht]
  have hderiv := hGF.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp v (hG.differentiableAt (by simp)) (hF.differentiableAt (by simp)),
    fderiv_id] at hderiv
  refine ⟨hF, ?_⟩
  intro a b hab
  have ha := congrArg (fun T : V(d) →L[ℂ] V(d) ↦ T a) hderiv
  have hb := congrArg (fun T : V(d) →L[ℂ] V(d) ↦ T b) hderiv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  exact ha.symm.trans ((congrArg (fderiv ℂ G (F v)) hab).trans hb)

variable [ChartedSpace V(d) {p // f p = y}] [IsManifold I(d) ω {p // f p = y}]

/-- Restriction of a smooth real potential to the fiber. -/
@[expose] noncomputable def fiberPotential
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) : C^∞⟮𝓘(ℝ, V(d)), {p // f p = y}; ℝ⟯ := by
  refine ⟨φ ∘ Subtype.val, fun x ↦ ?_⟩
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  let e := achart V(d) x
  let g := achart V(n) x.val
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hv := e.val.map_source hx
  have hg : (e.val.symm (e.val x)).val ∈ g.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have hF := (fiber_inclusion_chart (A e) e.val (hA e) g hv hg).1
  have hcomp := (smooth_in_chart φ g (g.val.map_source hg)).comp (e.val x)
    ((hF.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
  change ContDiffAt ℝ ∞ ((φ ∘ Subtype.val) ∘ e.val.symm) (e.val x)
  apply hcomp.congr_of_eventuallyEq
  have hi : ContinuousAt (fun t ↦ (e.val.symm t).val) (e.val x) :=
    continuous_subtype_val.continuousAt.comp (e.val.continuousAt_symm hv)
  filter_upwards [hi.eventually (g.val.open_source.eventually_mem hg)] with t ht
  simp only [Function.comp_apply, g.val.left_inv ht]

omit [IsManifold I(d) ω {p // f p = y}] in
/-- The restricted potential has the expected pointwise value. -/
theorem fiberPotential_apply
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (x : {p // f p = y}) :
    fiberPotential A hA φ x = φ x.val := rfl

/-- The complex Hessian of a restricted potential is its ambient Hessian
on the complex differential of the fiber inclusion. -/
theorem ddC_fiberPotential_apply
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (e : Chart d {p // f p = y})
    (g : Chart n X) {v : V(d)} (hv : v ∈ e.val.target)
    (hg : (e.val.symm v).val ∈ g.val.source) (a b : V(d)) :
    (ddC d {p // f p = y} (fiberPotential A hA φ)).val e v ![a,b] =
      (ddC n X φ).val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v a,
          fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v b] := by
  let F := fun t ↦ g.val (e.val.symm t).val
  have hF := (fiber_inclusion_chart (A e) e.val (hA e) g hv hg).1
  have he : fiberPotential A hA φ ∘ e.val.symm =ᶠ[𝓝 v] (φ ∘ g.val.symm) ∘ F := by
    have hi : ContinuousAt (fun t ↦ (e.val.symm t).val) v :=
      continuous_subtype_val.continuousAt.comp (e.val.continuousAt_symm hv)
    filter_upwards [hi.eventually (g.val.open_source.eventually_mem hg)] with t ht
    simp only [Function.comp_apply, fiberPotential_apply, F, g.val.left_inv ht]
  rw [ddC_apply _ e hv, ddC_apply _ g (g.val.map_source hg)]
  change localDDC (fiberPotential A hA φ ∘ e.val.symm) v ![a,b] =
    localDDC (φ ∘ g.val.symm) (F v) ![fderiv ℂ F v a, fderiv ℂ F v b]
  rw [localDDC_congr he]
  unfold localDDC
  exact extDeriv_dC_comp_complex ((smooth_in_chart φ g (g.val.map_source hg)).of_le (by simp))
    (hF.of_le (by simp)) a b

/-- The closed fiber form determined by a volume, potential and nonzero scale. -/
@[expose] noncomputable def fiberMetric (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (a : ℝ) : ↥(closedForms d {p // f p = y}) :=
  a⁻¹ • (ricciVolume (inducedFiberVolume Ω A hA) + ddC d {p // f p = y} (fiberPotential A hA φ))

/-- Under the soliton form equation, the fiber form is the ambient form
on the differential of the inclusion. -/
theorem fiberMetric_apply (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) {a : ℝ} (ha : a ≠ 0)
    (w : ↥(closedForms n X)) (hw : ricciVolume Ω + ddC n X φ = a • w)
    (e : Chart d {p // f p = y}) (g : Chart n X) {v : V(d)}
    (hv : v ∈ e.val.target) (hg : (e.val.symm v).val ∈ g.val.source)
    (u t : V(d)) :
    (fiberMetric Ω A hA φ a).val e v ![u,t] =
      w.val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
          fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t] := by
  have he := congrArg (fun q : ↥(closedForms n X) ↦
    q.val g (g.val (e.val.symm v).val)
      ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
        fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t]) hw
  change (ricciVolume Ω).val g _ _ + (ddC n X φ).val g _ _ = a * w.val g _ _ at he
  change a⁻¹ * ((ricciVolume (inducedFiberVolume Ω A hA)).val e v ![u,t] +
    (ddC d {p // f p = y} (fiberPotential A hA φ)).val e v ![u,t]) = _
  rw [ricciVolume_inducedFiber_apply Ω A hA e g hv hg u t,
    ddC_fiberPotential_apply A hA φ e g hv hg u t, he, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- A positive ambient form induces a positive form on every fiber. -/
theorem fiberMetric_positive (Ω : PositiveVolume n X)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) {a : ℝ} (ha : a ≠ 0)
    (w : ↥(closedForms n X)) (hw : ricciVolume Ω + ddC n X φ = a • w)
    (hpos : IsPositiveForm w) : IsPositiveForm (fiberMetric Ω A hA φ a) := by
  intro e v hv u hu
  let g := achart V(n) (e.val.symm v).val
  have hg : (e.val.symm v).val ∈ g.val.source := mem_chart_source _ _
  have hF := fiber_inclusion_chart (A e) e.val (hA e) g hv hg
  have hn : fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u ≠ 0 := by
    intro hzero
    apply hu
    apply hF.2
    simpa only [map_zero] using hzero
  rw [fiberMetric_apply Ω A hA φ ha w hw e g hv hg]
  simpa only [map_smul] using hpos g _ (g.val.map_source hg) _ hn

/-- The fiber form of a Kähler–Ricci shrinker is positive without a
compactness assumption on the fiber. -/
theorem shrinker_fiberMetric_positive [T3Space X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    IsPositiveForm (fiberMetric hs.positive.volume A hA φ a) :=
  fiberMetric_positive hs.positive.volume A hA φ hs.scale_pos.ne' w hs.equation hs.positive

/-- The induced shrinker fiber form pairs as the ambient Kähler form. -/
theorem shrinker_fiberMetric_apply [T3Space X]
    {w : ↥(closedForms n X)} {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w φ a)
    (A : Chart d {p // f p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)
    (e : Chart d {p // f p = y}) (g : Chart n X) {v : V(d)}
    (hv : v ∈ e.val.target) (hg : (e.val.symm v).val ∈ g.val.source)
    (u t : V(d)) :
    (fiberMetric hs.positive.volume A hA φ a).val e v ![u,t] =
      w.val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
          fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t] :=
  fiberMetric_apply hs.positive.volume A hA φ hs.scale_pos.ne' w hs.equation e g hv hg u t

end KAWA
