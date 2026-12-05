module

public import LeanGeometry.Ilmanen1995.ScalarLevelTransversality
import LeanGeometry.Ilmanen1995.RegularLevelTangent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Tactic.FinCases

/-! # Compatibility of material and regular product charts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem injective_of_planar_frame {L : Plane →L[ℝ] E}
    (hL : LinearIndependent ℝ (fun i ↦ L (frame i))) : Injective L := by
  have hb : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  exact LinearMap.injective_of_linearIndependent
    (f := L.toLinearMap) (by rw [hb,(Module.Basis.finTwoProd ℝ).span_eq]) hL

/-- The transition between two material charts is (C^1) on the actual
overlap if their position maps are (C^1) and the target chart immerses.
Inverting a fixed tangent projection gives the transition locally. -/
public theorem contDiffOn_material_chart_transition_of_immersed_position
    (F : M → E) (a b : OpenPartialHomeomorph M Plane) (p q : Plane → M)
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hFa : ContDiffOn ℝ 1 (F ∘ p) a.target) (hFb : ContDiffOn ℝ 1 (F ∘ q) b.target)
    (hImm : ∀ w ∈ b.target, Injective (fderiv ℝ (F ∘ q) w)) :
    ContDiffOn ℝ 1 (a.symm.trans b) (a.symm.trans b).source := by
  let e := a.symm.trans b
  intro z hz
  let w := e z
  have hz₁ : z ∈ a.target := hz.1
  have hz₂ : a.symm z ∈ b.source := hz.2
  have hw : w ∈ b.target := b.map_source hz₂
  have hPos : ContDiffAt ℝ 1 (F ∘ q) w := (hFb w hw).contDiffAt (b.open_target.mem_nhds hw)
  let D := fderiv ℝ (F ∘ q) w
  let T := LinearMap.range D.toLinearMap
  let A : Plane ≃ₗ[ℝ] T := LinearEquiv.ofInjective D.toLinearMap (hImm w hw)
  let P : E →L[ℝ] Plane := A.symm.toLinearMap.toContinuousLinearMap.comp T.orthogonalProjectionOnto
  have hPD : P.comp D = (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change A.symm (T.orthogonalProjectionOnto (D v)) = v
    have h : T.orthogonalProjectionOnto (D v) = A v :=
      T.orthogonalProjectionOnto_mem_subspace_eq_self (A v)
    rw [h, A.symm_apply_apply]
  let G := P ∘ F ∘ q
  have hG : ContDiffAt ℝ 1 G w := P.contDiff.contDiffAt.comp w hPos
  have hG' : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ Plane).toContinuousLinearMap w :=
    hPD ▸ P.hasFDerivAt.comp w (hPos.differentiableAt one_ne_zero).hasFDerivAt
  let B := hG.toOpenPartialHomeomorph G hG' one_ne_zero
  have hwB : w ∈ B.source := hG.mem_toOpenPartialHomeomorph_source hG' one_ne_zero
  let K := P ∘ F ∘ p
  have hK : ContDiffAt ℝ 1 K z :=
    P.contDiff.contDiffAt.comp z ((hFa z hz₁).contDiffAt (a.open_target.mem_nhds hz₁))
  have hKG : K z = G w := by
    change P (F (p z)) = P (F (q w))
    rw [hp hz₁,hq hw]
    exact congrArg (P ∘ F) (b.left_inv hz₂).symm
  have hInv : ContDiffAt ℝ 1 B.symm (K z) := hKG ▸ hG.to_localInverse hG' one_ne_zero
  have hNear : e =ᶠ[𝓝 z] (B.symm ∘ K) := by
    filter_upwards [e.open_source.mem_nhds hz, (e.continuousAt hz).eventually
      (B.open_source.mem_nhds hwB)] with v hv hvB
    have hv₁ : v ∈ a.target := hv.1
    have hv₂ : a.symm v ∈ b.source := hv.2
    have hvTarget : e v ∈ b.target := b.map_source hv₂
    have hKe : K v = B (e v) := by
      change P (F (p v)) = P (F (q (e v)))
      rw [hp hv₁,hq hvTarget]
      exact congrArg (P ∘ F) (b.left_inv hv₂).symm
    change e v = B.symm (K v)
    rw [hKe,B.left_inv hvB]
  exact ((hInv.comp z hK).congr_of_eventuallyEq hNear).contDiffWithinAt

/-- A nonzero Jacobian for a pair of differentiable planar scalar
functions makes their two covectors linearly independent in order. -/
public theorem linearIndependent_fderiv_pair_of_det_ne_zero
    {f g : Plane → ℝ} {z : Plane} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hDet : (fderiv ℝ (fun v ↦ (f v,g v)) z).toLinearMap.det ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ f z,fderiv ℝ g z] := by
  let D := fderiv ℝ (fun v ↦ (f v,g v)) z
  let e := D.toContinuousLinearEquivOfDetNeZero hDet
  have he : (e : Plane →L[ℝ] Plane) = D := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero D hDet
  have hEval (v : Plane) :
      fderiv ℝ f z (e.symm v) = v.1 ∧ fderiv ℝ g z (e.symm v) = v.2 := by
    have hv : D (e.symm v) = v :=
      (DFunLike.congr_fun he (e.symm v)).symm.trans (e.apply_symm_apply v)
    unfold D at hv
    rw [hf.fderiv_prodMk hg] at hv
    exact ⟨congrArg Prod.fst hv,congrArg Prod.snd hv⟩
  apply linearIndependent_fin2.mpr
  constructor
  · change fderiv ℝ g z ≠ 0
    intro hZero
    have h := (hEval (0,1)).2
    rw [hZero,zero_apply] at h
    exact zero_ne_one h
  · intro c h
    change c • fderiv ℝ g z = fderiv ℝ f z at h
    have h' := DFunLike.congr_fun h (e.symm (1,0))
    rw [smul_apply,(hEval (1,0)).2,(hEval (1,0)).1,smul_zero] at h'
    exact zero_ne_one h'

section Registered

variable [ChartedSpace Plane M] [MeasurableSpace M]
  {S : ProperImmersedSurfaceSlice M E} {f : M → ℝ}

namespace RegularMaterialScalarLevel

/-- A regular product chart maps smoothly back to every overlapping
original material chart. -/
public theorem contDiffOn_product_to_original (L : RegularMaterialScalarLevel S f) (i j : ℕ) :
    ContDiffOn ℝ 1 ((L.charts i).symm.trans (S.charts j))
      ((L.charts i).symm.trans (S.charts j)).source :=
  contDiffOn_material_chart_transition_of_immersed_position S.position (L.charts i) (S.charts j)
    (L.inverse i) (S.inverse j) (L.product_charts i).2.1 (S.inverse_eq j) (L.position_smooth i)
    ((S.smooth j).of_le (by norm_num)) (fun z hz ↦ injective_of_planar_frame (S.frameIndependent j z hz))

/-- An original material chart maps smoothly into every overlapping
regular product chart. -/
public theorem contDiffOn_original_to_product (L : RegularMaterialScalarLevel S f) (i j : ℕ) :
    ContDiffOn ℝ 1 ((S.charts i).symm.trans (L.charts j))
      ((S.charts i).symm.trans (L.charts j)).source :=
  contDiffOn_material_chart_transition_of_immersed_position S.position (S.charts i) (L.charts j)
    (S.inverse i) (L.inverse j) (S.inverse_eq i) (L.product_charts j).2.1
    ((S.smooth i).of_le (by norm_num)) (L.position_smooth j)
    (fun z hz ↦ injective_of_planar_frame (L.immersion j z hz))

/-- A scalar that is (C^1) in the original atlas is (C^1) in every
registered regular product chart. The equality only uses the actual
chart overlap, never the inverse extensions outside it. -/
public theorem contDiffOn_comp_inverse_of_original (L : RegularMaterialScalarLevel S f)
    (g : M → ℝ) (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ S.inverse i) (S.charts i).target) (i : ℕ) :
    ContDiffOn ℝ 1 (g ∘ L.inverse i) (L.charts i).target := by
  let a := L.charts i
  intro z hz
  obtain ⟨j,hj⟩ := S.cover (a.symm z)
  let b := S.charts j
  let e := a.symm.trans b
  have hzE : z ∈ e.source := ⟨hz,hj⟩
  have hE : ContDiffAt ℝ 1 e z :=
    ((L.contDiffOn_product_to_original i j) z hzE).contDiffAt (e.open_source.mem_nhds hzE)
  have hzB : e z ∈ b.target := b.map_source hj
  have hG : ContDiffAt ℝ 1 (g ∘ S.inverse j) (e z) :=
    ((hg j) (e z) hzB).contDiffAt (b.open_target.mem_nhds hzB)
  have hNear : g ∘ L.inverse i =ᶠ[𝓝 z] (g ∘ S.inverse j) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hzE] with v hv
    have hvA : v ∈ a.target := hv.1
    have hvB : a.symm v ∈ b.source := hv.2
    change g (L.inverse i v) = g (S.inverse j (b (a.symm v)))
    rw [(L.product_charts i).2.1 hvA, S.inverse_eq j (b.map_source hvB), b.left_inv hvB]
  exact ((hG.comp z hE).congr_of_eventuallyEq hNear).contDiffWithinAt

/-- A second score, smooth in the original material atlas, has
almost-everywhere transverse cuts on any fixed previously chosen regular
level. -/
public theorem ae_vertical_fderiv_ne_zero_of_original (L : RegularMaterialScalarLevel S f)
    (g : M → ℝ) (hg : ∀ i, ContDiffOn ℝ 1 (g ∘ S.inverse i) (S.charts i).target) :
    ∀ᵐ u : ℝ ∂volume, ∀ i t, (L.value,t) ∈ (L.charts i).target →
      g (L.inverse i (L.value,t)) = u →
      fderiv ℝ (g ∘ L.inverse i) (L.value,t) (0,1) ≠ 0 :=
  L.ae_vertical_fderiv_ne_zero g (L.contDiffOn_comp_inverse_of_original g hg)

/-- The determinant of the pair of actual chart functions is nonzero in
an original material chart wherever the second function has nonzero
vertical derivative in an overlapping product chart for the first. -/
public theorem pair_fderiv_det_ne_zero_of_vertical_fderiv_ne_zero
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ)
    (hg : ∀ a, ContDiffOn ℝ 1 (g ∘ S.inverse a) (S.charts a).target)
    {i j : ℕ} {z : Plane} (hz : z ∈ (S.charts i).target)
    (hzL : S.inverse i z ∈ (L.charts j).source)
    (hVertical : fderiv ℝ (g ∘ L.inverse j) ((L.charts j) (S.inverse i z)) (0,1) ≠ 0) :
    (fderiv ℝ (fun v ↦ (f (S.inverse i v),g (S.inverse i v))) z).toLinearMap.det ≠ 0 := by
  let a := S.charts i
  let b := L.charts j
  let e := a.symm.trans b
  let w := e z
  have hzB : a.symm z ∈ b.source := S.inverse_eq i hz ▸ hzL
  have hzE : z ∈ e.source := ⟨hz,hzB⟩
  have hwB : w ∈ b.target := b.map_source hzB
  have hwE : w ∈ e.target := e.map_source hzE
  have he : DifferentiableAt ℝ e z :=
    ((L.contDiffOn_original_to_product i j).differentiableOn one_ne_zero).differentiableAt
      (e.open_source.mem_nhds hzE)
  have heInvOn : ContDiffOn ℝ 1 e.symm e.target := by
    change ContDiffOn ℝ 1 e.symm e.symm.source
    simpa only [e,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using L.contDiffOn_product_to_original j i
  have heInv : DifferentiableAt ℝ e.symm w :=
    (heInvOn.differentiableOn one_ne_zero).differentiableAt (e.open_target.mem_nhds hwE)
  have hLeft : (fderiv ℝ (e.symm : Plane → Plane) w).comp (fderiv ℝ e z) =
      ContinuousLinearMap.id ℝ Plane := by
    have hEq : (e.symm : Plane → Plane) ∘ e =ᶠ[𝓝 z] id := e.eventually_left_inverse hzE
    rw [← (heInv.hasFDerivAt.comp z he.hasFDerivAt).fderiv, hEq.fderiv_eq (𝕜 := ℝ), fderiv_id]
  have heDet : (fderiv ℝ e z).toLinearMap.det ≠ 0 := by
    have hInj : Injective (fderiv ℝ e z) :=
      (show LeftInverse (fderiv ℝ (e.symm : Plane → Plane) w) (fderiv ℝ e z)
        from DFunLike.congr_fun hLeft).injective
    exact fun hZero ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hZero) (LinearMap.ker_eq_bot.mpr hInj)
  let H := g ∘ L.inverse j
  let Q (v : Plane) := (v.1,H v)
  have hH : DifferentiableAt ℝ H w :=
    ((L.contDiffOn_comp_inverse_of_original g hg j).differentiableOn one_ne_zero).differentiableAt
      (b.open_target.mem_nhds hwB)
  have hQ := differentiableAt_fst.prodMk hH
  have hQFD : HasFDerivAt Q ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ H w)) w :=
    hasFDerivAt_fst.prodMk hH.hasFDerivAt
  have hQDet : (fderiv ℝ Q w).toLinearMap.det ≠ 0 := by
    have hEq := congrArg Prod.snd (fderiv_apply_level_axis_eq_det (e := Q) hQ (.of_forall fun _ ↦ rfl))
    have hEval : (fderiv ℝ Q w (0,1)).2 = fderiv ℝ H w (0,1) := by
      rw [hQFD.fderiv]
      rfl
    change (fderiv ℝ Q w (0,1)).2 = (fderiv ℝ Q w).toLinearMap.det at hEq
    have hVert : fderiv ℝ H w (0,1) ≠ 0 := by
      change fderiv ℝ (g ∘ L.inverse j) (b (a.symm z)) (0,1) ≠ 0
      rw [← S.inverse_eq i hz]
      exact hVertical
    rwa [← hEq,hEval]
  have hPair : (fun v ↦ (f (S.inverse i v),g (S.inverse i v))) =ᶠ[𝓝 z] Q ∘ e := by
    filter_upwards [e.open_source.mem_nhds hzE] with v hv
    have hvA : v ∈ a.target := hv.1
    have hvB : a.symm v ∈ b.source := hv.2
    have hInv : L.inverse j (e v) = a.symm v :=
      ((L.product_charts j).2.1 (b.map_source hvB)).trans (b.left_inv hvB)
    have hFst : (e v).1 = f (a.symm v) := (L.product_charts j).2.2 hvB
    change (f (S.inverse i v),g (S.inverse i v)) = ((e v).1,g (L.inverse j (e v)))
    rw [S.inverse_eq i hvA,hInv,hFst]
  rw [hPair.fderiv_eq (𝕜 := ℝ), (hQ.hasFDerivAt.comp z he.hasFDerivAt).fderiv,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_ne_zero hQDet heDet

/-- The chartwise pair determinant at any intersection of the old level
and a transverse value of the new score. The registered full level atlas
supplies the overlapping product chart. -/
public theorem pair_fderiv_det_ne_zero_at_intersection_of_transverse
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ)
    (hg : ∀ a, ContDiffOn ℝ 1 (g ∘ S.inverse a) (S.charts a).target) {u : ℝ}
    (hTrans : ∀ j t, (L.value,t) ∈ (L.charts j).target →
      g (L.inverse j (L.value,t)) = u →
      fderiv ℝ (g ∘ L.inverse j) (L.value,t) (0,1) ≠ 0)
    {i : ℕ} {z : Plane} (hz : z ∈ (S.charts i).target)
    (hOld : f (S.inverse i z) = L.value) (hNew : g (S.inverse i z) = u) :
    (fderiv ℝ (fun v ↦ (f (S.inverse i v),g (S.inverse i v))) z).toLinearMap.det ≠ 0 := by
  let x := S.inverse i z
  obtain ⟨j,hj⟩ := mem_iUnion.mp (L.full_regular_level
    (show x ∈ f ⁻¹' {L.value} from hOld))
  let b := L.charts j
  have hFst : (b x).1 = L.value := ((L.product_charts j).2.2 hj).trans hOld
  have hPoint : (L.value,(b x).2) = b x := Prod.ext hFst.symm rfl
  have hMem : b x ∈ b.target := b.map_source hj
  have hInv : L.inverse j (b x) = x :=
    ((L.product_charts j).2.1 hMem).trans (b.left_inv hj)
  have hv := hTrans j (b x).2 (hPoint.symm ▸ hMem) (by rw [hPoint,hInv]; exact hNew)
  rw [hPoint] at hv
  exact L.pair_fderiv_det_ne_zero_of_vertical_fderiv_ne_zero g hg hz hj hv

/-- On the intersection of a fixed regular level and a transverse
second value, the covectors in any actual original chart are linearly
independent. This is the ordered pair used for local sector charts. -/
public theorem linearIndependent_fderiv_pair_at_intersection_of_transverse
    (L : RegularMaterialScalarLevel S f) (g : M → ℝ)
    (hg : ∀ a, ContDiffOn ℝ 1 (g ∘ S.inverse a) (S.charts a).target) {u : ℝ}
    (hTrans : ∀ j t, (L.value,t) ∈ (L.charts j).target →
      g (L.inverse j (L.value,t)) = u →
      fderiv ℝ (g ∘ L.inverse j) (L.value,t) (0,1) ≠ 0)
    {i : ℕ} {z : Plane} (hz : z ∈ (S.charts i).target)
    (hf : DifferentiableAt ℝ (f ∘ S.inverse i) z)
    (hOld : f (S.inverse i z) = L.value) (hNew : g (S.inverse i z) = u) :
    LinearIndependent ℝ ![fderiv ℝ (f ∘ S.inverse i) z,fderiv ℝ (g ∘ S.inverse i) z] :=
  linearIndependent_fderiv_pair_of_det_ne_zero hf
    (((hg i).differentiableOn one_ne_zero).differentiableAt ((S.charts i).open_target.mem_nhds hz))
    (L.pair_fderiv_det_ne_zero_at_intersection_of_transverse g hg hTrans hz hOld hNew)

end RegularMaterialScalarLevel
end Registered
end LeanGeometry.Ilmanen1995
