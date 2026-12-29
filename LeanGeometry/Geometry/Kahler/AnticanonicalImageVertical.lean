module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Geometry.Kahler.DirectFamilyChart
import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Vertical metric volume for the anticanonical tensor

The metric on the canonical line of the fiber uses the determinant
of the vertical Gram matrix. The ambient matrix may have arbitrary
mixed entries. We construct this volume for holomorphic immersions,
including the inclusions of the model fibers in a trivialization.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter Function Matrix IsManifold
open scoped ContDiff Manifold Topology ComplexOrder

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n r d : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    {w : ↥(closedForms n X)}

private theorem gram_det_smooth (w : ↥(closedForms n X)) (q : Chart n X)
    {F : V(r) → V(n)} {z : V(r)} (hF : ContDiffAt ℂ ω F z) (hq : F z ∈ q.val.target) :
    ContDiffAt ℝ ∞ (fun t ↦
      let J := LinearMap.toMatrix' (fderiv ℂ F t).toLinearMap
      (Jᴴ * metricMatrix w q (F t) * J).det.re) z := by
  let J := fun t ↦ LinearMap.toMatrix' (fderiv ℂ F t).toLinearMap
  let G := fun t ↦ metricMatrix w q (F t)
  have hJ (i : Fin n) (j : Fin r) : ContDiffAt ℝ ∞ (fun t ↦ J t i j) z := by
    have he := (hF.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := Pi.single j 1))
    exact (contDiffAt_pi.mp he i).restrict_scalars ℝ
  have hG (i j : Fin n) : ContDiffAt ℝ ∞ (fun t ↦ G t i j) z :=
    (metricMatrix_entry_smooth w q hq i j).comp z ((hF.of_le (m := ∞) (by simp)).restrict_scalars ℝ)
  have hM (i j : Fin r) : ContDiffAt ℝ ∞ (fun t ↦ ((J t)ᴴ * G t * J t) i j) z := by
    simp only [Matrix.mul_apply, conjTranspose_apply]
    exact ContDiffAt.sum fun k _ ↦ (ContDiffAt.sum fun l _ ↦
      (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z (hJ l i)).mul (hG l k)).mul (hJ k j)
  have hm : ContDiffAt ℝ ∞ (fun t ↦ ((J t)ᴴ * G t * J t).det) z := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hM (σ i) i)
  exact reCLM.contDiff.contDiffAt.comp z hm

private theorem gram_det_change
    {J : Matrix (Fin n) (Fin r) ℂ} {G : Matrix (Fin n) (Fin n) ℂ}
    (B : Matrix (Fin r) (Fin r) ℂ) :
    ((J * B)ᴴ * G * (J * B)).det.re = normSq B.det * (Jᴴ * G * J).det.re := by
  have h : ((J * B)ᴴ * G * (J * B)).det = (normSq B.det : ℂ) * (Jᴴ * G * J).det := by
    rw [conjTranspose_mul, show Bᴴ * Jᴴ * G * (J * B) = Bᴴ * (Jᴴ * G * J) * B by
      simp only [Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose,
      Complex.star_def, Complex.normSq_eq_conj_mul_self]
    exact mul_right_comm _ _ _
  rw [h, Complex.re_ofReal_mul]

variable [IsManifold I(n) ω X] [IsManifold I(r) ω N]

/-- The pullback volume of a holomorphic immersion is uniquely determined
by its rectangular Jacobian in arbitrary source and target charts. -/
theorem IsPositiveForm.existsUnique_immersionVolume (hw : IsPositiveForm w)
    {ι : N → X} (hc : Continuous ι)
    (hι : ∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
      ι (e.val.symm z) ∈ q.val.source →
        ContDiffAt ℂ ω (q.val ∘ ι ∘ e.val.symm) z ∧
        Injective (fderiv ℂ (q.val ∘ ι ∘ e.val.symm) z)) :
    ∃! Γ : PositiveVolume r N, ∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
      ι (e.val.symm z) ∈ q.val.source →
        let F := q.val ∘ ι ∘ e.val.symm
        let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
        Γ.density e z = (Jᴴ * metricMatrix w q (F z) * J).det.re := by
  classical
  let D (e : Chart r N) (q : Chart n X) (z : V(r)) :=
    let F := q.val ∘ ι ∘ e.val.symm
    let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
    (Jᴴ * metricMatrix w q (F z) * J).det.re
  let ρ (e : Chart r N) (z : V(r)) :=
    if z ∈ e.val.target then D e (achart V(n) (ι (e.val.symm z))) z else 0
  have he (e : Chart r N) (q : Chart n X) {z : V(r)}
      (hz : z ∈ e.val.target) (hq : ι (e.val.symm z) ∈ q.val.source) :
      ρ e z = D e q z := by
    let a := achart V(n) (ι (e.val.symm z))
    let F := q.val ∘ ι ∘ e.val.symm
    let H := a.val ∘ q.val.symm
    have hF : F z ∈ q.val.target := q.val.map_source hq
    have ha : q.val.symm (F z) ∈ a.val.source := by
      rw [show q.val.symm (F z) = _ from q.val.left_inv hq]
      exact mem_chart_source _ _
    have hcomp : a.val ∘ ι ∘ e.val.symm =ᶠ[𝓝 z] H ∘ F := by
      filter_upwards [(hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
        (q.val.open_source.eventually_mem hq)] with t ht
      change a.val (ι (e.val.symm t)) = a.val (q.val.symm (q.val (ι (e.val.symm t))))
      rw [q.val.left_inv (show ι (e.val.symm t) ∈ q.val.source from ht)]
    have hL : LinearMap.toMatrix' (fderiv ℂ (a.val ∘ ι ∘ e.val.symm) z).toLinearMap =
        LinearMap.toMatrix' (fderiv ℂ H (F z)).toLinearMap *
          LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap := by
      rw [hcomp.fderiv_eq, fderiv_comp z
        ((chart_change_contDiffAt q a hF ha).differentiableAt (by simp))
        ((hι e q z hz hq).1.differentiableAt (by simp))]
      exact LinearMap.toMatrix'_comp _ _
    have hm := metricMatrix_change w q a hF ha
    rw [show q.val.symm (F z) = _ from q.val.left_inv hq] at hm
    unfold ρ
    rw [ite_eq_left hz]
    change D e a z = _
    dsimp only [D]
    rw [hL, hm, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hpos (e : Chart r N) (z : V(r)) (hz : z ∈ e.val.target) : 0 < ρ e z := by
    let q := achart V(n) (ι (e.val.symm z))
    have hq : ι (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ ι ∘ e.val.symm) z).toLinearMap
    have hJ : Injective J.mulVec := by
      intro u v huv
      exact (hι e q z hz hq).2
        ((LinearMap.toMatrix'_mulVec _ u).symm.trans (huv.trans (LinearMap.toMatrix'_mulVec _ v)))
    rw [he e q hz hq]
    exact (Complex.pos_iff.mp ((hw.posDef q (q.val.map_source hq)).conjTranspose_mul_mul_same
      hJ).det_pos).1
  have hs (e : Chart r N) (z : V(r)) (hz : z ∈ e.val.target) :
      ContDiffAt ℝ ∞ (ρ e) z := by
    let q := achart V(n) (ι (e.val.symm z))
    have hq : ι (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    apply (gram_det_smooth w q (hι e q z hz hq).1 (q.val.map_source hq)).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz,
      (hc.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
        (q.val.open_source.eventually_mem hq)] with t ht ht'
    exact he e q ht ht'
  have hch (e g : Chart r N) (z : V(r)) (hz : z ∈ e.val.target)
      (hg : e.val.symm z ∈ g.val.source) :
      ρ e z = normSq (chartJac e g z) * ρ g (g.val (e.val.symm z)) := by
    let q := achart V(n) (ι (e.val.symm z))
    have hq : ι (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
    let B := g.val ∘ e.val.symm
    let G := q.val ∘ ι ∘ g.val.symm
    have hB : B z ∈ g.val.target := g.val.map_source hg
    have hq' : ι (g.val.symm (B z)) ∈ q.val.source := by
      rwa [show g.val.symm (B z) = _ from g.val.left_inv hg]
    have hcomp : q.val ∘ ι ∘ e.val.symm =ᶠ[𝓝 z] G ∘ B := by
      filter_upwards [(e.val.continuousAt_symm hz).eventually
        (g.val.open_source.eventually_mem hg)] with t ht
      simp only [Function.comp_apply, G, B, g.val.left_inv ht]
    have hL : LinearMap.toMatrix' (fderiv ℂ (q.val ∘ ι ∘ e.val.symm) z).toLinearMap =
        LinearMap.toMatrix' (fderiv ℂ G (B z)).toLinearMap *
          LinearMap.toMatrix' (fderiv ℂ B z).toLinearMap := by
      rw [hcomp.fderiv_eq, fderiv_comp z ((hι g q (B z) hB hq').1.differentiableAt (by simp))
        ((chart_change_contDiffAt e g hz hg).differentiableAt (by simp))]
      exact LinearMap.toMatrix'_comp _ _
    change ρ e z = normSq (chartJac e g z) * ρ g (B z)
    rw [he e q hz hq, he g q hB hq']
    dsimp only [D]
    rw [hL, hcomp.eq_of_nhds, gram_det_change]
    rfl
  let Γ : PositiveVolume r N := ⟨ρ, fun _ _ hz ↦ ite_eq_right hz, hpos, hs, hch⟩
  refine ⟨Γ, fun e q _ hz hq ↦ he e q hz hq, ?_⟩
  intro Γ' hΓ'
  apply volume_ext
  intro e z hz
  let q := achart V(n) (ι (e.val.symm z))
  have hq : ι (e.val.symm z) ∈ q.val.source := mem_chart_source _ _
  exact (hΓ' e q z hz hq).trans (he e q hz hq).symm


/-- The actual vertical metric volume at a fixed parameter of a
holomorphic family. The derivative uses only the fiber variables.
The map need not preserve the ambient metric. -/
theorem IsPositiveForm.existsUnique_directFamilyVerticalVolume (hw : IsPositiveForm w)
    (T : OpenPartialHomeomorph (V(d) × N) X)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (y : V(d)) (hy : ∀ p, (y,p) ∈ T.source) :
    ∃! Γ : PositiveVolume r N, ∀ (e : Chart r N) (q : Chart n X) z, z ∈ e.val.target →
      T (y,e.val.symm z) ∈ q.val.source →
        let F := fun t ↦ q.val (T (y,e.val.symm t))
        let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
        Γ.density e z = (Jᴴ * metricMatrix w q (F z) * J).det.re := by
  let ι := fun p ↦ T (y,p)
  have hι : ContMDiff I(r) I(n) ω ι := fun p ↦
    (hT.contMDiffAt (T.open_source.mem_nhds (hy p))).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  apply hw.existsUnique_immersionVolume hι.continuous
  intro e q z hz hq
  let F := q.val ∘ ι ∘ e.val.symm
  let G := fun u ↦ e.val (T.symm (q.val.symm u)).2
  have he := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  have ha := subset_maximalAtlas (I := I(n)) (n := ω) q.property
  have hF : ContDiffAt ℂ ω F z := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas ha hq).comp z
      ((hι _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)))
  have hq' : q.val.symm (F z) = T (y,e.val.symm z) := q.val.left_inv hq
  have ht : q.val.symm (F z) ∈ T.target := by rw [hq']; exact T.map_source (hy _)
  have hs : (T.symm (q.val.symm (F z))).2 ∈ e.val.source := by
    rw [hq', T.left_inv (hy _)]
    exact e.val.map_target hz
  have hG₀ : ContMDiffAt I(n) (I(d).prod I(r)) ω (T.symm ∘ q.val.symm) (F z) :=
    (hR.contMDiffAt (T.open_target.mem_nhds ht)).comp (F z)
      (contMDiffAt_symm_of_mem_maximalAtlas ha (q.val.map_source hq))
  have hG : ContDiffAt ℂ ω G (F z) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas he hs).comp (F z) hG₀.snd)
  have hGF : G ∘ F =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.eventually_mem hz,
      (hι.continuous.continuousAt.comp (e.val.continuousAt_symm hz)).eventually
        (q.val.open_source.eventually_mem hq)] with t ht ht'
    change e.val (T.symm (q.val.symm (q.val (T (y,e.val.symm t))))).2 = t
    rw [q.val.left_inv (show T (y,e.val.symm t) ∈ q.val.source from ht'),
      T.left_inv (hy _), e.val.right_inv ht]
  refine ⟨hF, LeftInverse.injective (g := fderiv ℂ G (F z)) ?_⟩
  intro v
  change ((fderiv ℂ G (F z)).comp (fderiv ℂ F z)) v = v
  rw [← fderiv_comp z (hG.differentiableAt (by simp)) (hF.differentiableAt (by simp)),
    hGF.fderiv_eq, fderiv_id]
  rfl

local notation "Fib(" f "," y ")" => {p // f p = y}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]

/-- The same construction on a submersion fiber needs only the adapted
atlas. This vertical metric volume is distinct in definition from the
relative density induced by the ambient volume. -/
theorem IsPositiveForm.existsUnique_fiberVerticalVolume (hw : IsPositiveForm w)
    (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val) :
    ∃! Γ : PositiveVolume r Fib(f,y), ∀ (e : Chart r Fib(f,y)) (q : Chart n X) z,
      z ∈ e.val.target → (e.val.symm z).val ∈ q.val.source →
        let F := fun t ↦ q.val (e.val.symm t).val
        let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
        Γ.density e z = (Jᴴ * metricMatrix w q (F z) * J).det.re := by
  exact hw.existsUnique_immersionVolume (ι := (Subtype.val : Fib(f,y) → X))
    continuous_subtype_val (fun e q _ hz hq ↦ fiber_inclusion_chart (A e) e.val (hA e) q hz hq)

end LeanGeometry.Kahler
