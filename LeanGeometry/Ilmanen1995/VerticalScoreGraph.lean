module

public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Affine vertical graphs of regular scalar levels -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology
open scoped ContDiff NNReal

local notation "Plane" => ℝ × ℝ

/-- In a fixed planar coordinate system, a scalar whose vertical derivative
is strictly positive at the center has a local C² graph as its zero level.
The actual positive side is precisely the strict epigraph, and the graph
is Lipschitz on the entire smaller closed horizontal interval. -/
public theorem exists_C2_verticalScoreGraph {U : Set Plane} (hU : IsOpen U) (h0 : (0 : Plane) ∈ U)
    {f : Plane → ℝ} (hC2 : ContDiffOn ℝ 2 f U) (hf0 : f 0 = 0)
    (hVert : 0 < fderiv ℝ f 0 (0,1)) :
    ∃ (a b : ℝ) (φ : ℝ → ℝ) (K : ℝ≥0), 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧
      ContDiffOn ℝ 2 φ (Icc (-a) a) ∧ LipschitzOnWith K φ (Icc (-a) a) ∧
      MapsTo φ (Icc (-a) a) (Ioo (-b) b) ∧ (Ioo (-a) a ×ˢ Ioo (-b) b ⊆ U) ∧
      ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
        (f p = 0 ↔ p.2 = φ p.1) ∧ (0 < f p ↔ φ p.1 < p.2) ∧
          0 < fderiv ℝ f p (0,1) := by
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hl : l ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h ((1 : ℝ),0)
    change (1 : ℝ) = 0 at he
    exact one_ne_zero he
  have hLin : LinearIndependent ℝ ![fderiv ℝ (fun q : Plane ↦ q.1) 0,fderiv ℝ f 0] := by
    rw [show fderiv ℝ (fun q : Plane ↦ q.1) 0 = l from (l.hasFDerivAt).fderiv]
    exact linearIndependent_pair_of_covector_transverse hl (v := (0,1)) rfl hVert.ne'
  obtain ⟨d,R,hR,h0D,hDU,hTarget,hCenter,hRead,_,hDSmooth⟩ :=
    exists_rectangular_chart_of_independent_scalar_differentials
      (by simp [Module.finrank_prod] : Module.finrank ℝ Plane = 2) (by decide : (2 : ℕ∞ω) ≠ 0) hU h0
      (contDiff_fst.contDiffOn : ContDiffOn ℝ 2 (fun q : Plane ↦ q.1) U) hC2 hLin
  have h0T : (0 : Plane) ∈ d.target := hCenter ▸ d.map_source h0D
  have hD0 : d.symm 0 = 0 := (congrArg d.symm hCenter).symm.trans (d.left_inv h0D)
  have hCont : ContinuousAt (fun v : Plane ↦ fderiv ℝ f v (0,1)) 0 :=
    ((hC2.contDiffAt (hU.mem_nhds h0)).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have hNear : ∀ᶠ v in 𝓝 (0 : Plane), v ∈ d.source ∧ 0 < fderiv ℝ f v (0,1) :=
    (show ∀ᶠ v in 𝓝 (0 : Plane), v ∈ d.source from d.open_source.mem_nhds h0D).and
      (hCont.preimage_mem_nhds (Ioi_mem_nhds hVert))
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp hNear
  have hBox : Ioo (-b) b ×ˢ Ioo (-b) b ⊆ {v : Plane | v ∈ d.source ∧ 0 < fderiv ℝ f v (0,1)} := by
    have hRect : ball (0 : Plane) b = Ioo (-b) b ×ˢ Ioo (-b) b := by
      change ball ((0 : ℝ), (0 : ℝ)) b = _
      rw [← ball_prod_same]
      simp only [Real.ball_eq_Ioo,zero_sub,zero_add]
    rwa [← hRect]
  let ψ (x : ℝ) := d.symm (x,0)
  let φ (x : ℝ) := (ψ x).2
  have hψ0 : ψ 0 = 0 := hD0
  have hφ0 : φ 0 = 0 := congrArg Prod.snd hD0
  have hψC : ContinuousAt ψ 0 := by
    exact (d.symm.continuousAt h0T).comp_of_eq (continuous_id.prodMk continuous_const).continuousAt rfl
  have hφC : ContinuousAt φ 0 := hψC.snd
  have hφZ : φ 0 ∈ Ioo (-b) b := hφ0.symm ▸ ⟨neg_neg_of_pos hb,hb⟩
  have hNearφ : ∀ᶠ x in 𝓝 (0 : ℝ), φ x ∈ Ioo (-b) b :=
    hφC.preimage_mem_nhds (isOpen_Ioo.mem_nhds hφZ)
  obtain ⟨B,hBPos,hBφ⟩ := Metric.mem_nhds_iff.mp hNearφ
  let a := min B (min b R) / 2
  have hMin : 0 < min B (min b R) := lt_min hBPos (lt_min hb hR)
  have ha : 0 < a := half_pos hMin
  have haB : a < B := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hab : a < b := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haR : a < R := (half_lt_self hMin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hIntervalSub {c : ℝ} (hac : a < c) : Icc (-a) a ⊆ Ioo (-c) c :=
    fun _ h ↦ ⟨(neg_lt_neg hac).trans_le h.1,h.2.trans_lt hac⟩
  have hMap (s : ℝ) (hs : s ∈ Icc (-a) a) : (s,0) ∈ d.target := by
    rw [hTarget]
    exact ⟨hIntervalSub haR hs,neg_neg_of_pos hR,hR⟩
  have hΦMap : MapsTo φ (Icc (-a) a) (Ioo (-b) b) := fun s hs ↦
    hBφ (by simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hIntervalSub haB hs)
  have hΦ : ContDiffOn ℝ 2 φ (Icc (-a) a) :=
    (hDSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hMap).snd
  obtain ⟨K,hK⟩ := hΦ.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hReadφ (s : ℝ) (hs : s ∈ Icc (-a) a) : f (s,φ s) = 0 := by
    have he := hRead (d.map_target (hMap s hs))
    rw [d.right_inv (hMap s hs)] at he
    have h1 : (ψ s).1 = s := by
      simpa only [show (0 : Plane).1 = 0 from rfl,sub_zero] using (congrArg Prod.fst he).symm
    have h2 : f (ψ s) = 0 := by simpa only [hf0,sub_zero] using (congrArg Prod.snd he).symm
    rw [← h2]
    exact congrArg f (Prod.ext h1.symm rfl)
  have hSmallBox : Ioo (-a) a ×ˢ Ioo (-b) b ⊆ Ioo (-b) b ×ˢ Ioo (-b) b :=
    Set.prod_mono (Ioo_subset_Icc_self.trans (hIntervalSub hab)) Subset.rfl
  refine ⟨a,b,φ,K,ha,hb,hφ0,hΦ,hK,hΦMap,fun _ hz ↦ hDU (hBox (hSmallBox hz)).1,?_⟩
  intro v hv
  let g (t : ℝ) := f (v.1,t)
  have hBoxT (t : ℝ) (ht : t ∈ Ioo (-b) b) : (v.1,t) ∈ d.source ∧ 0 < fderiv ℝ f (v.1,t) (0,1) :=
    hBox ⟨(hSmallBox hv).1,ht⟩
  have hgDer (t : ℝ) (ht : t ∈ Ioo (-b) b) : HasDerivAt g (fderiv ℝ f (v.1,t) (0,1)) t := by
    have hD := ((hC2.contDiffAt (hU.mem_nhds (hDU (hBoxT t ht).1))).differentiableAt (by decide))
    have hline : HasDerivAt (fun s : ℝ ↦ (v.1,s)) ((0 : ℝ),1) t := by
      have h := ((hasDerivAt_id t).smul_const (((0 : ℝ),1) : Plane)).const_add (v.1, 0)
      convert h using 1
      · funext s
        exact Prod.ext (by change v.1 = v.1 + s * 0; ring) (by change s = 0 + s * 1; ring)
      · simp
    exact hD.hasFDerivAt.comp_hasDerivAt t hline
  have hMono : StrictMonoOn g (Ioo (-b) b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht ↦ (hgDer t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [isOpen_Ioo.interior_eq] at ht
    rw [(hgDer t ht).deriv]
    exact (hBoxT t ht).2
  have hφV : φ v.1 ∈ Ioo (-b) b := hΦMap (Ioo_subset_Icc_self hv.1)
  have hzero : g (φ v.1) = 0 := hReadφ v.1 (Ioo_subset_Icc_self hv.1)
  exact ⟨by rw [← hzero]; exact (hMono.injOn.eq_iff hv.2 hφV),
    by rw [← hzero]; exact hMono.lt_iff_lt hφV hv.2,(hBox (hSmallBox hv)).2⟩

end LeanGeometry.Ilmanen1995
