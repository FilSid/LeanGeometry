module

public import LeanGeometry.Ilmanen1995.CyclicPiecewiseFenchel
public import LeanGeometry.Ilmanen1995.RegularSpherePieceTangentJoins
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fenchel's total curvature bound on the genuine material sphere periods -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Filter Set Topology
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "J" => Icc (0 : ℝ) 1
local notation "J°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E) {y : E} {r : ℝ}

private theorem chartDerivative_injective (j : ℕ) {z : Plane} (hz : z ∈ (S.charts j).target) :
    Injective (fderiv ℝ (S.position ∘ S.inverse j) z) := by
  let b := Module.Basis.finTwoProd ℝ
  have hb : (b : Fin 2 → Plane) = ![(1,0),(0,1)] := by
    funext i
    fin_cases i <;> simp [b]
  apply LinearMap.injective_of_linearIndependent
    (f := (fderiv ℝ (S.position ∘ S.inverse j) z).toLinearMap) (by rw [b.span_eq])
  rw [hb]
  exact S.frameIndependent j z hz

set_option maxHeartbeats 550000 in
/-- A closed native sphere phase has an ambient `C²` extension across
its two endpoints. The extension uses the genuine immersed chart germ
at each endpoint, and its tangent derivative agrees with every native
chart through each point of the closed piece. -/
public theorem exists_ambient_regular_extension_of_closedSpherePhase
    (α : ℝ → ↥(S.position ⁻¹' Metric.sphere y r)) (hα : ContinuousOn α J)
    (hGeom : ∀ j t, t ∈ J → (α t).val ∈ (S.charts j).source →
      ContDiffAt ℝ 2 (fun u ↦ materialComplexChart (S.charts j) (α u).val) t ∧
      deriv (fun u ↦ materialComplexChart (S.charts j) (α u).val) t ≠ 0) :
    ∃ Γ : ℝ → E, EqOn Γ (fun t ↦ S.position (α t).val) J ∧
      ∀ t ∈ J, ContDiffAt ℝ 2 Γ t ∧ deriv Γ t ≠ 0 ∧
        ∀ j, (α t).val ∈ (S.charts j).source →
          deriv Γ t = deriv ((S.position ∘ S.inverse j) ∘ fun u ↦ (S.charts j) (α u).val) t := by
  let H (t : ℝ) := S.position (α t).val
  let Q (j : ℕ) (t : ℝ) := (S.charts j) (α t).val
  let G (j : ℕ) := (S.position ∘ S.inverse j) ∘ Q j
  have hLocal (j : ℕ) {t : ℝ} (ht : t ∈ J) (hj : (α t).val ∈ (S.charts j).source) :
      ContDiffAt ℝ 2 (G j) t ∧ deriv (G j) t ≠ 0 ∧ G j =ᶠ[𝓝[J] t] H := by
    let C := Complex.equivRealProdCLM
    let A (u : ℝ) := materialComplexChart (S.charts j) (α u).val
    obtain ⟨hA,hAnonzero⟩ := hGeom j t ht hj
    have hQA : (C ∘ A) = Q j := funext (fun u ↦ C.apply_symm_apply _)
    have hQ : ContDiffAt ℝ 2 (Q j) t := hQA ▸ C.contDiff.comp_contDiffAt t hA
    have hDQ := C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hA.differentiableAt (by decide)).hasDerivAt
    have hDQ' : HasDerivAt (Q j) (C (deriv A t)) t := hQA ▸ hDQ
    have hz := (S.charts j).map_source hj
    have hP := (S.smooth j).contDiffAt ((S.charts j).open_target.mem_nhds hz)
    have hD := (hP.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hDQ'
    have hNZ : deriv (G j) t ≠ 0 := by
      rw [hD.deriv]
      intro hz'
      have hc := S.chartDerivative_injective j hz (hz'.trans (map_zero _).symm)
      exact hAnonzero (C.injective (hc.trans C.map_zero.symm))
    have hNear : ∀ᶠ u in 𝓝[J] t, (α u).val ∈ (S.charts j).source :=
      ((continuous_subtype_val.continuousAt.comp_continuousWithinAt (hα t ht))).eventually
        ((S.charts j).open_source.mem_nhds hj)
    refine ⟨hP.comp t hQ,hNZ, hNear.mono ?_⟩
    intro u hu
    change S.position (S.inverse j ((S.charts j) (α u).val)) = S.position (α u).val
    rw [S.inverse_eq j ((S.charts j).map_source hu),(S.charts j).left_inv hu]
  obtain ⟨j₀,hj₀⟩ := S.cover (α 0).val
  obtain ⟨j₁,hj₁⟩ := S.cover (α 1).val
  let Γ (u : ℝ) := if u < 0 then G j₀ u else if 1 < u then G j₁ u else H u
  have hRead : EqOn Γ H J := fun t ht ↦ by
    simp only [Γ,ite_eq_right (not_lt.mpr ht.1),ite_eq_right (not_lt.mpr ht.2)]
  have hReadWithin {t : ℝ} : Γ =ᶠ[𝓝[J] t] H := by
    have hMem : ∀ᶠ u in 𝓝[J] t, u ∈ J := self_mem_nhdsWithin
    exact hMem.mono hRead
  have h₀ : Γ =ᶠ[𝓝 (0 : ℝ)] G j₀ := by
    have he := eventually_nhdsWithin_iff.mp (hLocal j₀ (by simp) hj₀).2.2
    filter_upwards [he,Iio_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht hlt
    by_cases h : t < 0
    · simp only [Γ,ite_eq_left h]
    · exact (hRead (show t ∈ J from ⟨le_of_not_gt h,hlt.le⟩)).trans
        (ht ⟨le_of_not_gt h,hlt.le⟩).symm
  have h₁ : Γ =ᶠ[𝓝 (1 : ℝ)] G j₁ := by
    have he := eventually_nhdsWithin_iff.mp (hLocal j₁ (by simp) hj₁).2.2
    filter_upwards [he,Ioi_mem_nhds (by norm_num : (0:ℝ)<1)] with t ht hgt
    by_cases h : 1 < t
    · simp only [Γ,ite_eq_right (not_lt.mpr hgt.le),ite_eq_left h]
    · exact (hRead (show t ∈ J from ⟨hgt.le,le_of_not_gt h⟩)).trans
        (ht ⟨hgt.le,le_of_not_gt h⟩).symm
  have hG (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 2 Γ t ∧ deriv Γ t ≠ 0 := by
    rcases eq_or_lt_of_le ht.1 with he | hp
    · subst t
      obtain ⟨hC,hn,_⟩ := hLocal j₀ (by simp) hj₀
      exact ⟨hC.congr_of_eventuallyEq h₀,h₀.deriv_eq.trans_ne hn⟩
    rcases eq_or_lt_of_le ht.2 with he | hp'
    · subst t
      obtain ⟨hC,hn,_⟩ := hLocal j₁ (by simp) hj₁
      exact ⟨hC.congr_of_eventuallyEq h₁,h₁.deriv_eq.trans_ne hn⟩
    obtain ⟨j,hj⟩ := S.cover (α t).val
    obtain ⟨hC,hn,hNear⟩ := hLocal j ht hj
    have hJ : J ∈ 𝓝 t := Icc_mem_nhds hp hp'
    have hEq : Γ =ᶠ[𝓝 t] G j := nhdsWithin_eq_nhds.mpr hJ ▸ hReadWithin.trans hNear.symm
    exact ⟨hC.congr_of_eventuallyEq hEq,hEq.deriv_eq.trans_ne hn⟩
  refine ⟨Γ,hRead,fun t ht ↦ ⟨(hG t ht).1,(hG t ht).2,?_⟩⟩
  intro j hj
  obtain ⟨hC,_,hNear⟩ := hLocal j ht hj
  have he : Γ =ᶠ[𝓝[J] t] G j := hReadWithin.trans hNear.symm
  exact (uniqueDiffOn_Icc_zero_one t ht).eq_deriv J
    ((hG t ht).1.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt
    (((hC.differentiableAt (by decide)).hasDerivAt.hasDerivWithinAt).congr_of_eventuallyEq_of_mem he ht)

variable [T2Space M] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
/-- Each period has regular ambient extensions whose positions and oriented
unit tangents agree at every join, including the final return. -/
public theorem exists_nativeSphereCyclic_traces (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) ((S.charts j) x) ≠ 0) :
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    Finite K ∧ ∃ (β : K → ℝ → ↥L) (N : K → ℕ) (Γ : ∀ k, Fin (N k) → ℝ → E),
      (∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
        InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k}) ∧
      ∀ k, (∀ i, EqOn (Γ k i) (fun t ↦ S.position (β k ((i.val : ℝ)+t)).val) J ∧
          (∀ t ∈ J, ContDiffAt ℝ 2 (Γ k i) t ∧ deriv (Γ k i) t ≠ 0) ∧
          ∀ j t, t ∈ J° → (β k ((i.val : ℝ)+t)).val ∈ (S.charts j).source →
            ContDiffAt ℝ 2 (fun u ↦ (S.charts j) (β k ((i.val : ℝ)+u)).val) t) ∧
        (∀ i j, finiteBoundaryAfter i j → Γ k i 1 = Γ k j 0) ∧
        ∀ i j, finiteBoundaryAfter i j →
          NormedSpace.normalize (deriv (Γ k i) 1) = NormedSpace.normalize (deriv (Γ k j) 0) := by
  intro L K
  obtain ⟨hFin,β,N,hβ,hPieces⟩ := S.exists_piecewiseC2_periodicSphereComponentTraces y hr hReg
  choose α hRead hGeom using hPieces
  have hCont (k : K) (i : Fin (N k)) : ContinuousOn (α k i) J := by
    have hShift : Continuous (fun t : ℝ ↦ (i.val : ℝ)+t) := continuous_const.add continuous_id
    refine ((hβ k).2.1.comp hShift).continuousOn.congr ?_
    exact fun t ht ↦ (hRead k i t ht).symm
  choose Γ hΓ hJet using fun k i ↦
    S.exists_ambient_regular_extension_of_closedSpherePhase (α k i) (hCont k i) (hGeom k i)
  refine ⟨hFin,β,N,Γ,hβ,?_⟩
  intro k
  obtain ⟨hN,hβC,hPer,hInj,_⟩ := hβ k
  have hAfter (i j : Fin (N k)) (hij : finiteBoundaryAfter i j) (t : ℝ) (ht : t ∈ J) :
      β k ((i.val : ℝ)+1+t) = α k j t := by
    rcases hij with h | ⟨h,hj⟩
    · have h' : (i.val : ℝ)+1 = j.val := by exact_mod_cast h
      rw [h']
      exact hRead k j t ht
    · have h' : (i.val : ℝ)+1 = N k := by exact_mod_cast h
      have hj' : (j.val : ℝ) = 0 := by exact_mod_cast hj
      rw [h',add_comm,(hPer t)]
      simpa only [hj',zero_add] using hRead k j t ht
  constructor
  · intro i
    refine ⟨fun t ht ↦ (hΓ k i ht).trans (congrArg (S.position ∘ Subtype.val) (hRead k i t ht).symm),
      fun t ht ↦ ⟨(hJet k i t ht).1,(hJet k i t ht).2.1⟩,?_⟩
    intro j t ht hj
    have hj' : (α k i t).val ∈ (S.charts j).source := hRead k i t (Ioo_subset_Icc_self ht) ▸ hj
    have hC := (hGeom k i j t (Ioo_subset_Icc_self ht) hj').1
    have hR := Complex.equivRealProdCLM.contDiff.comp_contDiffAt t hC
    have hNear : ∀ᶠ u in 𝓝 t, u ∈ J := Icc_mem_nhds ht.1 ht.2
    apply hR.congr_of_eventuallyEq
    filter_upwards [hNear] with u hu
    change (S.charts j) (β k ((i.val : ℝ)+u)).val =
      Complex.equivRealProdCLM (materialComplexChart (S.charts j) (α k i u).val)
    rw [hRead k i u hu]
    exact (Complex.equivRealProdCLM.apply_symm_apply _).symm
  · constructor
    · intro i j hij
      have hA := hRead k i 1 (by simp)
      have hB := hAfter i j hij 0 (by simp)
      rw [add_zero] at hB
      exact (hΓ k i (by simp)).trans ((congrArg (S.position ∘ Subtype.val)
        (hA.symm.trans hB)).trans (hΓ k j (by simp)).symm)
    · intro i j hij
      let x := (i.val : ℝ)+1
      have hx : 0 < x := by dsimp [x]; positivity
      have hxN : x ≤ N k := by dsimp [x]; exact_mod_cast i.isLt
      obtain ⟨m,hm⟩ := S.cover (β k x).val
      have hSphere : dist (S.position (β k x).val) y = r := (β k x).property
      have hRad : ‖S.position (β k x).val-y‖^2 = r^2 := by rw [← dist_eq_norm,hSphere]
      have hLeft (t : ℝ) (ht : t ∈ J) : β k (x-1+t) = α k i t := by
        simpa only [x,add_sub_cancel_right] using hRead k i t ht
      have hRight (t : ℝ) (ht : t ∈ J) : β k (x+t) = α k j t := hAfter i j hij t ht
      have hM₀ : (α k i 1).val ∈ (S.charts m).source := hRead k i 1 (by simp) ▸ hm
      have hM₁ : (α k j 0).val ∈ (S.charts m).source := by
        have he := hRight 0 (by simp)
        rw [add_zero] at he
        exact he ▸ hm
      obtain ⟨hC₀,hN₀⟩ := hGeom k i m 1 (by simp) hM₀
      obtain ⟨hC₁,hN₁⟩ := hGeom k j m 0 (by simp) hM₁
      rw [(hJet k i 1 (by simp)).2.2 m hM₀,(hJet k j 0 (by simp)).2.2 m hM₁]
      exact S.unitTangent_eq_at_regularSphere_pieceJoin hβC hx hxN hPer hInj hLeft hRight
        m hm (hReg m _ hm hRad) (hC₀.differentiableAt (by decide))
        (hC₁.differentiableAt (by decide)) hN₀ hN₁

set_option maxHeartbeats 800000 in
/-- Fenchel's lower bound holds for each actual connected component of
an immersed regular material sphere. Every summand parametrizes the
same material phase piece as the original once-around trace, with its
own ambient speed and ambient curvature vector. -/
public theorem exists_nativeSphereFenchel_traces (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) ((S.charts j) x) ≠ 0) :
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    Finite K ∧ ∃ (β : K → ℝ → ↥L) (N : K → ℕ) (Γ : ∀ k, Fin (N k) → ℝ → E),
      (∀ k, 0 < N k ∧ Continuous (β k) ∧ Periodic (β k) (N k : ℝ) ∧
        InjOn (β k) (Ioc 0 (N k : ℝ)) ∧ β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k}) ∧
      ∀ k, (∀ i, EqOn (Γ k i) (fun t ↦ S.position (β k ((i.val : ℝ)+t)).val) J ∧
          (∀ t ∈ J, ContDiffAt ℝ 2 (Γ k i) t ∧ deriv (Γ k i) t ≠ 0) ∧
          ∀ j t, t ∈ J° → (β k ((i.val : ℝ)+t)).val ∈ (S.charts j).source →
            ContDiffAt ℝ 2 (fun u ↦ (S.charts j) (β k ((i.val : ℝ)+u)).val) t) ∧
        2 * Real.pi ≤ ∑ i : Fin (N k), ∫ t in (0 : ℝ)..1,
          ‖curveCurvatureVector (Γ k i) t‖ * ‖deriv (Γ k i) t‖ := by
  obtain ⟨hFin,β,N,Γ,hβ,hΓ⟩ := S.exists_nativeSphereCyclic_traces y hr hReg
  refine ⟨hFin,β,N,Γ,hβ,?_⟩
  intro k
  refine ⟨(hΓ k).1,?_⟩
  exact fenchel_sum_cyclic_piecewise_curvatureVector (hβ k).1 (Γ k)
    (fun i t ht ↦ (((hΓ k).1 i).2.1 t ht).1) (fun i t ht ↦ (((hΓ k).1 i).2.1 t ht).2)
    (hΓ k).2.1 (hΓ k).2.2

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
