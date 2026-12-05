module

public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasisGerms
public import LeanGeometry.Ilmanen1995.MaterialConvexBankLift
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.ClosedBoundaryPushBoxes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.ContinuousMap.Basic

/-! # Half-plane charts for material radial banks -/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set Topology
open scoped Topology

private noncomputable def sectorPolar (base : Circle) (w : ℝ × ℝ) : ℂ :=
  w.1 • ((slitRayDirection base (w.2 : AddCircle (1 : ℝ)) : Circle) : ℂ)

private theorem continuous_sectorPolar (base : Circle) : Continuous (sectorPolar base) :=
  continuous_fst.smul ((continuous_subtype_val.comp (slitRayDirection base).continuous).comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))

private theorem norm_sectorPolar (base : Circle) (w : ℝ × ℝ) (hw : 0 ≤ w.1) :
    ‖sectorPolar base w‖ = w.1 := by
  simp [sectorPolar,Real.norm_eq_abs,abs_of_nonneg hw]

private theorem closedSector_eq_image (base : Circle) (r a b : ℝ) :
    slitClosedRadialSector base r a b = sectorPolar base '' (Icc 0 r ×ˢ Icc a b) := by
  apply subset_antisymm
  · rintro _ ⟨⟨s,θ⟩,⟨hs,t,ht,rfl⟩,rfl⟩
    exact ⟨(s,t),⟨hs,ht⟩,rfl⟩
  · rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    exact ⟨(s,(t : AddCircle (1 : ℝ))),⟨hs,t,ht,rfl⟩,rfl⟩

private theorem sectorPolar_eq_iff (base : Circle) {r a b : ℝ} (hab₁ : b - a < 1)
    {u v : ℝ × ℝ} (hu : u ∈ Icc 0 r ×ˢ Icc a b) (hv : v ∈ Icc 0 r ×ˢ Icc a b) :
    sectorPolar base u = sectorPolar base v ↔ u.1 = v.1 ∧ (u.1 = 0 ∨ u.2 = v.2) := by
  constructor
  · intro h
    have hρ : u.1 = v.1 := by
      simpa only [norm_sectorPolar _ _ hu.1.1, norm_sectorPolar _ _ hv.1.1] using congrArg norm h
    refine ⟨hρ,?_⟩
    by_cases h0 : u.1 = 0
    · exact Or.inl h0
    · right
      have hPhase := (slitRayDirection base).injective (Circle.coe_injective
        (smul_right_injective ℂ h0 (by simpa only [sectorPolar, ← hρ] using h)))
      have hU : u.2 ∈ Ico a (a+1) := ⟨hu.2.1,hu.2.2.trans_lt (by linarith)⟩
      have hV : v.2 ∈ Ico a (a+1) := ⟨hv.2.1,hv.2.2.trans_lt (by linarith)⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hU hV).mp hPhase
  · rintro ⟨hρ,h0|hθ⟩
    · simp [sectorPolar,h0,← hρ]
    · simp [sectorPolar,hθ,hρ]

private noncomputable def upperPolar (a b : ℝ) (w : ℝ × ℝ) : ℂ :=
  w.1 • ((Complex.ofReal (Real.pi * ((w.2 - a) / (b - a)))) * Complex.I).exp

private theorem continuous_upperPolar (a b : ℝ) : Continuous (upperPolar a b) := by
  unfold upperPolar
  fun_prop

private theorem norm_upperPolar (a b : ℝ) (w : ℝ × ℝ) (hw : 0 ≤ w.1) :
    ‖upperPolar a b w‖ = w.1 := by
  rw [upperPolar,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, Real.exp_zero, mul_one]

private theorem upperPolar_arg (a b : ℝ) {w : ℝ × ℝ} (hab : a < b)
    (hw : w.2 ∈ Icc a b) (hρ : 0 < w.1) :
    (upperPolar a b w).arg = Real.pi * ((w.2 - a) / (b - a)) := by
  rw [upperPolar,Complex.real_smul,Complex.arg_real_mul _ hρ,Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  have hθ := mul_nonneg Real.pi_pos.le
    (div_nonneg (sub_nonneg.mpr hw.1) (sub_pos.mpr hab).le)
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  have hθ' : (w.2 - a) / (b - a) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hw.2])
  have hθ'' := mul_le_mul_of_nonneg_left hθ' Real.pi_pos.le
  linarith

private theorem upperPolar_eq_iff {r a b : ℝ} (hab : a < b)
    {u v : ℝ × ℝ} (hu : u ∈ Icc 0 r ×ˢ Icc a b) (hv : v ∈ Icc 0 r ×ˢ Icc a b) :
    upperPolar a b u = upperPolar a b v ↔ u.1 = v.1 ∧ (u.1 = 0 ∨ u.2 = v.2) := by
  constructor
  · intro h
    have hρ : u.1 = v.1 := by
      simpa only [norm_upperPolar _ _ _ hu.1.1, norm_upperPolar _ _ _ hv.1.1] using congrArg norm h
    refine ⟨hρ,?_⟩
    by_cases h0 : u.1 = 0
    · exact Or.inl h0
    · right
      have hu0 := lt_of_le_of_ne hu.1.1 (Ne.symm h0)
      have hv0 := hρ ▸ hu0
      have hθ := congrArg Complex.arg h
      rw [upperPolar_arg a b hab hu.2 hu0,upperPolar_arg a b hab hv.2 hv0] at hθ
      have hdiv := mul_left_cancel₀ Real.pi_ne_zero hθ
      apply (div_left_inj' (sub_ne_zero.mpr hab.ne')).mp at hdiv
      linarith
  · rintro ⟨hρ,h0|hθ⟩
    · simp [upperPolar,h0,← hρ]
    · simp [upperPolar,hθ,hρ]

private theorem upperPolar_im_nonneg {a b : ℝ} {w : ℝ × ℝ} (hab : a < b) (hw : w.2 ∈ Icc a b)
    (hρ : 0 ≤ w.1) : 0 ≤ (upperPolar a b w).im := by
  rcases hρ.eq_or_lt with h | h
  · simp [upperPolar,← h]
  · rw [← Complex.arg_nonneg_iff, upperPolar_arg a b hab hw h]
    exact mul_nonneg Real.pi_pos.le (div_nonneg (sub_nonneg.mpr hw.1) (sub_pos.mpr hab).le)

private theorem upperPolar_im_pos_iff {a b : ℝ} {w : ℝ × ℝ} (hab : a < b) (hw : w.2 ∈ Icc a b)
    (hρ : 0 ≤ w.1) : 0 < (upperPolar a b w).im ↔ 0 < w.1 ∧ w.2 ∈ Ioo a b := by
  rcases hρ.eq_or_lt with h0 | h0
  · simp [upperPolar,← h0]
  rw [upperPolar,Complex.real_smul,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_im,
    Complex.mul_im,Complex.ofReal_im,Complex.I_re,mul_zero,Complex.ofReal_re,Complex.I_im,mul_one,
    Complex.mul_re,sub_zero,Real.exp_zero,one_mul]
  rw [mul_pos_iff_of_pos_left h0]
  constructor
  · intro hSin
    refine ⟨h0,lt_of_le_of_ne hw.1 (fun hEq ↦ ?_),lt_of_le_of_ne hw.2 (fun hEq ↦ ?_)⟩
    · simp [← hEq] at hSin
    · simp [hEq,sub_ne_zero.mpr hab.ne',Real.sin_pi] at hSin
  · rintro ⟨_,hl,hh⟩
    exact Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (div_pos (sub_pos.mpr hl) (sub_pos.mpr hab)))
      (by
        have hθ : (w.2 - a) / (b - a) < 1 := (div_lt_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
        simpa only [mul_one] using mul_lt_mul_of_pos_left hθ Real.pi_pos)

private theorem upperPolar_image {r a b : ℝ} (hab : a < b) :
    upperPolar a b '' (Icc 0 r ×ˢ Icc a b) =
      {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im} := by
  apply subset_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨by simpa only [norm_upperPolar _ _ _ hw.1.1] using hw.1.2,
      upperPolar_im_nonneg hab hw.2 hw.1.1⟩
  · intro z hz
    let θ := a + (b - a) * (z.arg / Real.pi)
    have hzarg := Complex.arg_nonneg_iff.mpr hz.2
    have ht : θ ∈ Icc a b := by
      have h₀ := mul_nonneg (sub_pos.mpr hab).le (div_nonneg hzarg Real.pi_pos.le)
      have h₁ : z.arg / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by simpa using z.arg_le_pi)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr hab).le
      exact ⟨by dsimp [θ]; linarith,by dsimp [θ]; linarith⟩
    refine ⟨(‖z‖,θ),⟨⟨norm_nonneg _,hz.1⟩,ht⟩,?_⟩
    have hAngle : Real.pi * ((θ - a) / (b - a)) = z.arg := by
      dsimp [θ]
      field_simp [Real.pi_ne_zero, sub_ne_zero.mpr hab.ne']
      ring
    rw [upperPolar, hAngle, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

/-- Genuine angular straightening of a closed material radial sector,
including apertures larger than π. The selected closed phase interval
is shorter than one turn, so neither boundary ray is identified. -/
public theorem exists_slitClosedRadialSector_halfDisk {r a b : ℝ} (base : Circle)
    (hab : a < b) (hab₁ : b - a < 1) :
    ∃ H : ↥(slitClosedRadialSector base r a b) ≃ₜ {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im},
      (∀ z, ‖(H z : ℂ)‖ = ‖(z : ℂ)‖) ∧
      ∀ z : ↥(slitClosedRadialSector base r a b), ((z : ℂ) ∈ slitOpenRadialSector base r a b ↔ ‖(H z : ℂ)‖ < r ∧ 0 < (H z : ℂ).im) := by
  let W := ↥(Icc (0 : ℝ) r ×ˢ Icc a b)
  let : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let S := ↥(slitClosedRadialSector base r a b)
  let T := ↥{z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  let f : W → S := fun w ↦ ⟨sectorPolar base w.val,
    closedSector_eq_image base r a b ▸ mem_image_of_mem _ w.property⟩
  let g : W → T := fun w ↦ ⟨upperPolar a b w.val,
    upperPolar_image hab ▸ mem_image_of_mem _ w.property⟩
  have hf : Continuous f := ((continuous_sectorPolar base).comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := ((continuous_upperPolar a b).comp continuous_subtype_val).subtype_mk _
  have hfS : Surjective f := by
    rintro ⟨z,hz⟩
    rw [closedSector_eq_image] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨⟨w,hw⟩,rfl⟩
  have hgS : Surjective g := by
    rintro ⟨z,hz⟩
    rw [← upperPolar_image hab] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨⟨w,hw⟩,rfl⟩
  have hFib (u v : W) : f u = f v ↔ g u = g v := by
    rw [← Subtype.val_inj, ← Subtype.val_inj]
    change sectorPolar base u.val = sectorPolar base v.val ↔
      upperPolar a b u.val = upperPolar a b v.val
    rw [sectorPolar_eq_iff base hab₁ u.property v.property,upperPolar_eq_iff hab u.property v.property]
  have hQf := hf.isClosedMap.isQuotientMap hf hfS
  let h : S → T := fun z ↦ g (hfS.hasRightInverse.choose z)
  have hh (w : W) : h (f w) = g w :=
    (hFib _ _).mp (hfS.hasRightInverse.choose_spec (f w))
  have hComp : h ∘ f = g := funext hh
  have hCont : Continuous h := hQf.continuous_iff.mpr (hComp ▸ hg)
  have hInj : Injective h := by
    intro x y hx
    obtain ⟨u,rfl⟩ := hfS x
    obtain ⟨v,rfl⟩ := hfS y
    rw [hh,hh] at hx
    exact (hFib u v).mpr hx
  have hSurj : Surjective h := by
    intro y
    obtain ⟨u,rfl⟩ := hgS y
    exact ⟨f u,hh u⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_slitClosedRadialSector base r a b)
  let H : S ≃ₜ T := (Equiv.ofBijective h ⟨hInj,hSurj⟩).toHomeomorphOfContinuousClosed
    hCont hCont.isClosedMap
  · refine ⟨H,?_,?_⟩
    · intro z
      obtain ⟨w,rfl⟩ := hfS z
      change ‖(h (f w) : ℂ)‖ = ‖sectorPolar base w.val‖
      rw [hh, show (g w : ℂ) = upperPolar a b w.val from rfl,
        norm_upperPolar _ _ _ w.property.1.1, norm_sectorPolar _ _ w.property.1.1]
    · intro z
      obtain ⟨w,rfl⟩ := hfS z
      change (f w : ℂ) ∈ slitOpenRadialSector base r a b ↔
        ‖(h (f w) : ℂ)‖ < r ∧ 0 < (h (f w) : ℂ).im
      rw [hh]
      change sectorPolar base w.val ∈ slitOpenRadialSector base r a b ↔
        ‖upperPolar a b w.val‖ < r ∧ 0 < (upperPolar a b w.val).im
      rw [norm_upperPolar _ _ _ w.property.1.1, upperPolar_im_pos_iff hab w.property.2 w.property.1.1]
      constructor
      · rintro ⟨u,hu,he⟩
        have hEq := (sectorPolar_eq_iff base hab₁
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu) w.property).mp he
        refine ⟨hEq.1 ▸ hu.1.2,hEq.1 ▸ hu.1.1,?_⟩
        rcases hEq.2 with h0 | hθ
        · exact (hu.1.1.ne' h0).elim
        · exact hθ ▸ hu.2
      · rintro ⟨hR,hρ,hθ⟩
        exact ⟨w.val,⟨⟨hρ,hR⟩,hθ⟩,rfl⟩

section BankBlocks

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M}

/-- The compact, non-full-turn radial sector picks out one side germ at
each point of its physical closure inside the chart. The small connected
restrictions are obtained from actual convex subsets of its angular chart. -/
public theorem MaterialSlitRadialBankBasis.exists_connected_restriction_of_bank
    {x : M} {m : ℕ} (B : MaterialSlitRadialBankBasis A x m) (i : Fin m)
    (hWidth : B.nodes i.succ - B.nodes i.castSucc < 1)
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ B.radius) {y : M}
    (hy : y ∈ closure (B.bank s i)) {W : Set M} (hW : IsOpen W) (hyW : y ∈ W) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ IsConnected (V ∩ B.bank s i) := by
  let a := B.nodes i.castSucc
  let b := B.nodes i.succ
  let S := slitClosedRadialSector B.base s a b
  let D := closure (B.bank s i)
  let T : Set ℂ := {z | ‖z‖ ≤ s ∧ 0 ≤ z.im}
  let J : Set ℂ := {z | ‖z‖ < s ∧ 0 < z.im}
  have hSI : S ⊆ B.chart.source :=
    (slitClosedRadialSector_subset_closedBall _ _ _ _).trans
      ((closedBall_subset_closedBall hsR).trans B.source)
  obtain ⟨H,_,hH⟩ := exists_slitClosedRadialSector_halfDisk B.base
    (r := s) (B.strictMono_nodes Fin.castSucc_lt_succ) hWidth
  let E : S ≃ₜ D := B.chart.homeomorphOfImageSubsetSource hSI (B.closure_bank hs hsR i).symm
  let G : D ≃ₜ T := E.symm.trans H
  have hGPT (z : D) : z.val ∈ B.bank s i ↔ (G z).val ∈ J := by
    change z.val ∈ B.bank s i ↔ ‖(H (E.symm z) : ℂ)‖ < s ∧ 0 < (H (E.symm z) : ℂ).im
    rw [← hH (E.symm z)]
    constructor
    · rintro ⟨w,hw,he⟩
      have hWS : w ∈ B.chart.source :=
        ((slitOpenRadialSector_subset_ball _ _ _ _).trans
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hsR))).trans B.source hw
      have hEq : B.chart (E.symm z).val = B.chart w := by
        have h := congrArg Subtype.val (E.apply_symm_apply z)
        exact h.trans he.symm
      exact (B.chart.injOn (hSI (E.symm z).property) hWS hEq).symm ▸ hw
    · intro hz
      exact ⟨(E.symm z).val,hz,congrArg Subtype.val (E.apply_symm_apply z)⟩
  have hJ : J ⊆ T := fun _ hz ↦ ⟨hz.1.le,hz.2.le⟩
  have hConv : Convex ℝ J := by
    have hEq : J = ball (0 : ℂ) s ∩ Complex.im ⁻¹' Ioi 0 := by
      ext z
      simp only [J,mem_ofPred_eq,mem_inter_iff,mem_ball,dist_zero_right,mem_preimage,mem_Ioi]
    rw [hEq]
    exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage Complex.imLm)
  let z : D := ⟨y,hy⟩
  have hOpen : IsOpen (G.symm ⁻¹' (Subtype.val ⁻¹' W)) :=
    (hW.preimage continuous_subtype_val).preimage G.symm.continuous
  have hMem : G z ∈ G.symm ⁻¹' (Subtype.val ⁻¹' W) := by simpa [z] using hyW
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hMem)
  let Bδ := ball (G z).val δ
  let V' := G ⁻¹' (Subtype.val ⁻¹' Bδ)
  have hV' : IsOpen V' := (isOpen_ball.preimage continuous_subtype_val).preimage G.continuous
  obtain ⟨O,hO,hOeq⟩ := isOpen_induced_iff.mp hV'
  have hyO : y ∈ O := by
    have ht : z ∈ V' := mem_ball_self hδ
    rw [← hOeq] at ht
    exact ht
  let R := Bδ ∩ J
  have hRT : R ⊆ T := inter_subset_right.trans hJ
  let k : R → M := fun v ↦ (G.symm ⟨v.val,hRT v.property⟩).val
  have hCont : Continuous k := continuous_subtype_val.comp
    (G.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hEq : (O ∩ W) ∩ B.bank s i = range k := by
    apply subset_antisymm
    · rintro v ⟨⟨hvO,_⟩,hvP⟩
      let v' : D := ⟨v,subset_closure hvP⟩
      have hv' : v' ∈ V' := by rw [← hOeq]; exact hvO
      have hR : (G v').val ∈ R := ⟨hv',(hGPT v').mp hvP⟩
      exact ⟨⟨(G v').val,hR⟩, congrArg Subtype.val (G.symm_apply_apply v')⟩
    · rintro _ ⟨v,rfl⟩
      let w : T := ⟨v.val,hRT v.property⟩
      have hw : w ∈ ball (G z) δ := v.property.1
      have hwW : (G.symm w).val ∈ W := hSub hw
      have hv' : G.symm w ∈ V' := by
        change (G (G.symm w)).val ∈ Bδ
        rw [G.apply_symm_apply]
        exact v.property.1
      have hvP : (G.symm w).val ∈ B.bank s i := by
        apply (hGPT _).mpr
        rw [G.apply_symm_apply]
        exact v.property.2
      have hvO : (G.symm w).val ∈ O := by rw [← hOeq] at hv'; exact hv'
      exact ⟨⟨hvO,hwW⟩,hvP⟩
  refine ⟨O ∩ W,hO.inter hW,⟨hyO,hyW⟩,inter_subset_right,?_,?_⟩
  · obtain ⟨v,hv,hP⟩ := mem_closure_iff.mp hy (O ∩ W) (hO.inter hW) ⟨hyO,hyW⟩
    exact ⟨v,hv,hP⟩
  · have hPre : IsPreconnected R := ((convex_ball _ _).inter hConv).isPreconnected
    let : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hPre
    rw [hEq]
    exact isPreconnected_range hCont

end BankBlocks

section OpenRadialChart

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M}

/-- A genuine radial bank of aperture less than one turn yields an open
chart in the cut-open topology. Its real diameter is precisely the
material frontier in the selected lift, also for sectors wider than π. -/
public theorem MaterialSlitRadialBankBasis.exists_halfDisk_cutOpen_chart
    (hA : IsOpen A) {x : M} {m : ℕ} (B : MaterialSlitRadialBankBasis A x m)
    (i : Fin m) (hWidth : B.nodes i.succ - B.nodes i.castSucc < 1)
    (hLocal : ∀ z : ↥(closure A), ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A z.val ι))
    {r : ℝ} (hr : 0 < r) (hrR : r < B.radius)
    (p : MaterialCutOpen A) (hpx : p.project.val = x)
    (hpBank : p.side.IsOn (B.bank B.radius i)) :
    ∃ hp : p ∈ MaterialCutOpen.lift (B.window r) (B.bank B.radius i),
      ∃ H : ↥(MaterialCutOpen.lift (A := A) (B.window r) (B.bank B.radius i)) ≃ₜ
          {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im},
        (H ⟨p,hp⟩ : ℂ) = 0 ∧
          ∀ q : ↥(MaterialCutOpen.lift (A := A) (B.window r) (B.bank B.radius i)),
            q.val ∈ MaterialCutOpen.boundary A ↔ (H q : ℂ).im = 0 := by
  let a := B.nodes i.castSucc
  let b := B.nodes i.succ
  let S := slitClosedRadialSector B.base r a b
  let D := closure (B.bank r i)
  let T : Set ℂ := {z | ‖z‖ ≤ r ∧ 0 ≤ z.im}
  let U := MaterialCutOpen.lift (A := A) (B.window r) (B.bank B.radius i)
  let C : MaterialCenteredBankFamily A p.project.val (Fin m) := hpx ▸ B.centeredFamily
  have hCW : C.banks.window = B.window B.radius := by subst x; rfl
  have hCP : C.banks.bank i = B.bank B.radius i := by subst x; rfl
  have hBankSub : B.bank r i ⊆ B.bank B.radius i := by
    rw [← B.bank_inter_window hrR.le le_rfl i]
    exact inter_subset_left
  have hSI : S ⊆ B.chart.source :=
    (slitClosedRadialSector_subset_closedBall _ _ _ _).trans
      ((closedBall_subset_closedBall hrR.le).trans B.source)
  have hDA : D ⊆ closure A := closure_mono
    ((subset_iUnion (B.localBanks hr hrR.le).bank i).trans
      ((B.localBanks hr hrR.le).union_bank ▸ inter_subset_right))
  let K : Set ↥(closure A) := Subtype.val ⁻¹' D
  have hD : IsCompact D := by
    change IsCompact (closure (B.bank r i))
    rw [B.closure_bank hr hrR.le i]
    exact (isCompact_slitClosedRadialSector _ _ _ _).image_of_continuousOn
      (B.chart.continuousOn.mono hSI)
  have hK : IsCompact K := by
    exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
      rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr hDA]
      exact hD)
  have hKW : K ⊆ Subtype.val ⁻¹' C.banks.window := by
    rw [hCW]
    intro z hz
    change z.val ∈ closure (B.bank r i) at hz
    rw [B.closure_bank hr hrR.le i] at hz
    obtain ⟨u,hu,he⟩ := hz
    exact ⟨u,closedBall_subset_ball hrR (slitClosedRadialSector_subset_closedBall _ _ _ _ hu),he⟩
  have hKB : K ⊆ Subtype.val ⁻¹' closure (C.banks.bank i) := by
    rw [hCP]
    exact preimage_mono (closure_mono hBankSub)
  have hUnique (z : K) : ∃! g : MaterialBankGerm A z.val.val, g.IsOn (C.banks.bank i) := by
    obtain ⟨ι,_,⟨L⟩⟩ := hLocal z.val
    apply MaterialBankGerm.existsUnique_isOn_of_connected_restrictions
      C.banks i L (hKW z.property) (hKB z.property)
    rw [hCP]
    exact fun W hW hz ↦ B.exists_connected_restriction_of_bank i hWidth B.radius_pos le_rfl
      (closure_mono hBankSub z.property) hW hz
  let P := MaterialCutOpen.bankPatch C K i
  let f : P → K := fun q ↦ ⟨q.val.project,q.property.1⟩
  have hCont : Continuous f :=
    (MaterialCutOpen.continuous_project.comp continuous_subtype_val).subtype_mk _
  have hInj : Injective f := by
    rintro ⟨⟨y,g⟩,hg⟩ ⟨⟨z,k⟩,hk⟩ he
    have hyK : y ∈ K := hg.1
    have hyz : y = z := congrArg Subtype.val he
    subst z
    obtain ⟨w,_,hw⟩ := hUnique ⟨y,hyK⟩
    exact Subtype.ext (congrArg (MaterialCutOpen.mk y) ((hw g hg.2.2).trans (hw k hk.2.2).symm))
  have hSurj : Surjective f := by
    intro z
    obtain ⟨g,hg,_⟩ := hUnique z
    exact ⟨⟨⟨z.val,g⟩,z.property,hKW z.property,hg⟩,rfl⟩
  let : CompactSpace P := isCompact_iff_compactSpace.mp (MaterialCutOpen.isCompact_bankPatch
    C hKW hK i (MaterialCutOpen.isProperMap_project hLocal))
  let E : P ≃ₜ K := (Equiv.ofBijective f ⟨hInj,hSurj⟩).toHomeomorphOfContinuousClosed
    hCont hCont.isClosedMap
  let J : K ≃ₜ D :=
    { toFun := fun z ↦ ⟨z.val.val,z.property⟩
      invFun := fun z ↦ ⟨⟨z.val,hDA z.property⟩,z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let L : S ≃ₜ D := B.chart.homeomorphOfImageSubsetSource hSI (B.closure_bank hr hrR.le i).symm
  obtain ⟨H,hNorm,hOpen⟩ := exists_slitClosedRadialSector_halfDisk B.base
    (r := r) (B.strictMono_nodes Fin.castSucc_lt_succ) hWidth
  let G : P ≃ₜ T := (E.trans J).trans (L.symm.trans H)
  have hRead (q : P) : B.chart (L.symm ((E.trans J) q)).val = q.val.project.val := by
    exact congrArg Subtype.val (L.apply_symm_apply ((E.trans J) q))
  have hNormG (q : P) : ‖(G q : ℂ)‖ = ‖(L.symm ((E.trans J) q) : ℂ)‖ :=
    hNorm _
  have hU : U ⊆ P := by
    intro q hq
    have hCl := MaterialBankGerm.mem_closure_of_isOn hq.2
    have hWindow : q.project.val ∈ B.window r := hq.1
    have hKq : q.project ∈ K := by
      change q.project.val ∈ closure (B.bank r i)
      rw [← B.closure_bank_inter_closedBall hr hrR.le le_rfl i]
      exact ⟨hCl,image_mono ball_subset_closedBall hWindow⟩
    exact ⟨hKq,hKW hKq,hCP ▸ hq.2⟩
  have hRestr (q : P) : q.val ∈ U ↔ ‖(G q : ℂ)‖ < r := by
    rw [hNormG]
    have hS := hSI (L.symm ((E.trans J) q)).property
    constructor
    · intro hq
      obtain ⟨v,hv,hvEq⟩ := hq.1
      have hvS : v ∈ B.chart.source :=
        (ball_subset_closedBall.trans ((closedBall_subset_closedBall hrR.le).trans B.source)) hv
      have he := B.chart.injOn hS hvS ((hRead q).trans hvEq.symm)
      rwa [he,← dist_zero_right]
    · intro hq
      exact ⟨⟨(L.symm ((E.trans J) q)).val,by rwa [mem_ball,dist_zero_right],hRead q⟩,
        hCP ▸ q.property.2.2⟩
  let e₀ : U ≃ₜ {q : P // q.val ∈ U} :=
    { toFun := fun q ↦ ⟨⟨q.val,hU q.property⟩,q.property⟩
      invFun := fun q ↦ ⟨q.val.val,q.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e₁ : {z : T // ‖z.val‖ < r} ≃ₜ {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} :=
    { toFun := fun z ↦ ⟨z.val.val, z.property,z.val.property.2⟩
      invFun := fun z ↦ ⟨⟨z.val,z.property.1.le,z.property.2⟩,z.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let e := e₀.trans ((G.subtype hRestr).trans e₁)
  have hp : p ∈ U := ⟨hpx.symm ▸ (B.localBanks hr hrR.le).mem_window,hpBank⟩
  refine ⟨hp,e,?_,?_⟩
  · let q : P := ⟨p,hU hp⟩
    change (G q : ℂ) = 0
    rw [← norm_eq_zero,hNormG]
    apply norm_eq_zero.mpr
    exact B.chart.injOn (hSI (L.symm ((E.trans J) q)).property)
      (B.source (mem_closedBall_self B.radius_pos.le)) ((hRead q).trans (hpx.trans B.center.symm))
  · intro q
    let v : P := ⟨q.val,hU q.property⟩
    let u := L.symm ((E.trans J) v)
    have hz : ‖(G v : ℂ)‖ < r := (hRestr v).mp q.property
    have hIm : 0 ≤ (G v : ℂ).im := (G v).property.2
    have hFace : q.val.project.val ∈ A ↔ (u : ℂ) ∈ slitOpenRadialSector B.base r a b := by
      constructor
      · intro h
        have hDq : q.val.project.val ∈ closure (B.bank r i) := v.property.1
        have hvW : q.val.project.val ∈ B.window r := q.property.1
        have hP : q.val.project.val ∈ B.bank r i := by
          change q.val.project.val ∈ (B.localBanks hr hrR.le).bank i
          rw [← (B.localBanks hr hrR.le).closure_bank_inter_window_face i]
          exact ⟨hDq,hvW,h⟩
        obtain ⟨w,hw,he⟩ := hP
        have hwS := (slitOpenRadialSector_subset_ball _ _ _ _).trans
          (ball_subset_closedBall.trans ((closedBall_subset_closedBall hrR.le).trans B.source)) hw
        exact (B.chart.injOn (hSI u.property) hwS ((hRead v).trans he.symm)).symm ▸ hw
      · intro hu
        have hB : q.val.project.val ∈ B.bank r i := ⟨u.val,hu,hRead v⟩
        exact ((subset_iUnion (B.localBanks hr hrR.le).bank i).trans
          ((B.localBanks hr hrR.le).union_bank ▸ inter_subset_right)) hB
    have hh := hOpen u
    change (u : ℂ) ∈ slitOpenRadialSector B.base r a b ↔
      ‖(G v : ℂ)‖ < r ∧ 0 < (G v : ℂ).im at hh
    change q.val.project.val ∈ frontier A ↔ (G v : ℂ).im = 0
    rw [hA.frontier_eq]
    change q.val.project.val ∈ closure A ∧ q.val.project.val ∉ A ↔ _
    rw [and_iff_right q.val.project.property,hFace,hh,and_iff_right hz]
    exact ⟨fun h ↦ le_antisymm (not_lt.mp h) hIm,fun h ↦ h ▸ lt_irrefl _⟩

end OpenRadialChart

section HalfPlaneModel

private abbrev UpperCoordinates := ℝ × ↥(Ici (0 : ℝ))

private noncomputable def upperCoordinatesPoint (z : UpperCoordinates) : ℂ :=
  Complex.equivRealProdCLM.symm (z.1,z.2.val)

private theorem continuous_upperCoordinatesPoint : Continuous upperCoordinatesPoint :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private theorem upperCoordinatesPoint_im (z : UpperCoordinates) :
    (upperCoordinatesPoint z).im = z.2.val := by
  simp [upperCoordinatesPoint,Complex.equivRealProdCLM_symm_apply]

private noncomputable def halfDisk_upperCoordinates (r : ℝ) :
    ↥{z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} ≃ₜ
      ↥{z : UpperCoordinates | ‖upperCoordinatesPoint z‖ < r} where
  toFun z := ⟨(z.val.re,⟨z.val.im,z.property.2⟩),by
    change ‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z.val)‖ < r
    rw [Complex.equivRealProdCLM.symm_apply_apply]
    exact z.property.1⟩
  invFun z := ⟨upperCoordinatesPoint z.val,z.property,by
    rw [upperCoordinatesPoint_im]
    exact z.val.2.property⟩
  left_inv z := Subtype.ext (Complex.equivRealProdCLM.symm_apply_apply z.val)
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · change (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm
        (z.val.1,z.val.2.val))).1 = _
      rw [Complex.equivRealProdCLM.apply_symm_apply]
    · exact Subtype.ext (upperCoordinatesPoint_im z.val)
  continuous_toFun :=
    (((Complex.continuous_re.comp continuous_subtype_val).prodMk
      ((Complex.continuous_im.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_upperCoordinatesPoint.comp continuous_subtype_val).subtype_mk _

variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M}

/-- The half-disk on an actual selected radial bank is an inward chart in
the closed upper half-plane, centered at the given cut-open visit. -/
public theorem MaterialSlitRadialBankBasis.exists_halfPlane_cutOpen_chart
    (hA : IsOpen A) {x : M} {m : ℕ} (B : MaterialSlitRadialBankBasis A x m)
    (i : Fin m) (hWidth : B.nodes i.succ - B.nodes i.castSucc < 1)
    (hLocal : ∀ z : ↥(closure A), ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A z.val ι))
    (p : MaterialCutOpen A) (hpx : p.project.val = x)
    (hpBank : p.side.IsOn (B.bank B.radius i)) :
    ∃ e : OpenPartialHomeomorph (ℝ × ↥(Ici (0 : ℝ))) (MaterialCutOpen A),
      boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = p ∧
      ∀ z ∈ e.source, e z ∈ MaterialCutOpen.boundary A ↔ z.2.val = 0 := by
  classical
  let r := B.radius / 2
  have hr : 0 < r := half_pos B.radius_pos
  have hrR : r < B.radius := half_lt_self B.radius_pos
  obtain ⟨hp,H,hCenter,hBoundary⟩ := B.exists_halfDisk_cutOpen_chart hA i hWidth hLocal
    hr hrR p hpx hpBank
  let U := MaterialCutOpen.lift (A := A) (B.window r) (B.bank B.radius i)
  let V : Set UpperCoordinates := {z | ‖upperCoordinatesPoint z‖ < r}
  have hU : IsOpen U := MaterialCutOpen.isOpen_lift (B.localBanks hr hrR.le).isOpen_window
    ((B.localBanks B.radius_pos le_rfl).open_bank i)
  have hV : IsOpen V := continuous_upperCoordinatesPoint.norm.isOpen_preimage _ isOpen_Iio
  have hzV : boundaryHalfPlaneOrigin ∈ V := by
    change ‖Complex.equivRealProdCLM.symm (0,0)‖ < r
    simpa only [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl,map_zero,norm_zero] using hr
  let K : U ≃ₜ V := H.trans (halfDisk_upperCoordinates r)
  have hK0 : K ⟨p,hp⟩ = ⟨boundaryHalfPlaneOrigin,hzV⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Complex.re hCenter
    · exact Subtype.ext (congrArg Complex.im hCenter)
  let f : UpperCoordinates → MaterialCutOpen A := fun z ↦
    if hz : z ∈ V then (K.symm ⟨z,hz⟩).val else p
  let g : MaterialCutOpen A → UpperCoordinates := fun y ↦
    if hy : y ∈ U then (K ⟨y,hy⟩).val else boundaryHalfPlaneOrigin
  have hf : ∀ z (hz : z ∈ V), f z = (K.symm ⟨z,hz⟩).val := fun z hz ↦ dite_eq_left hz
  have hg : ∀ y (hy : y ∈ U), g y = (K ⟨y,hy⟩).val := fun y hy ↦ dite_eq_left hy
  let e : OpenPartialHomeomorph UpperCoordinates (MaterialCutOpen A) :=
    { toFun := f
      invFun := g
      source := V
      target := U
      map_source' := fun _ hz ↦ (hf _ hz).symm ▸ (K.symm ⟨_,hz⟩).property
      map_target' := fun _ hy ↦ (hg _ hy).symm ▸ (K ⟨_,hy⟩).property
      left_inv' := by
        intro z hz
        rw [hf z hz,hg _ (K.symm ⟨z,hz⟩).property]
        exact congrArg Subtype.val (K.apply_symm_apply ⟨z,hz⟩)
      right_inv' := by
        intro y hy
        rw [hg y hy,hf _ (K ⟨y,hy⟩).property]
        exact congrArg Subtype.val (K.symm_apply_apply ⟨y,hy⟩)
      open_source := hV
      open_target := hU
      continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp K.symm.continuous).congr fun z ↦ (hf z.val z.property).symm)
      continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp K.continuous).congr fun y ↦ (hg y.val y.property).symm) }
  refine ⟨e,hzV,?_,?_⟩
  · change f boundaryHalfPlaneOrigin = p
    rw [hf _ hzV]
    exact congrArg Subtype.val (K.symm_apply_eq.mpr hK0.symm)
  · intro z hz
    change f z ∈ MaterialCutOpen.boundary A ↔ z.2.val = 0
    rw [hf z hz,hBoundary]
    have h := congrArg (fun w : V ↦ w.val.2.val) (K.apply_symm_apply ⟨z,hz⟩)
    change (H (K.symm ⟨z,hz⟩) : ℂ).im = z.2.val at h
    rw [h]

omit [T2Space M] in
/-- At least two actual outgoing rays ensure every bank is strictly
shorter than one turn. This does not impose a convexity bound on the bank. -/
public theorem MaterialSlitRadialBankBasis.width_lt_one_of_two_le {x : M} {m : ℕ}
    (B : MaterialSlitRadialBankBasis A x m) (hm : 2 ≤ m) (i : Fin m) :
    B.nodes i.succ - B.nodes i.castSucc < 1 := by
  have h0 : 0 ≤ B.nodes i.castSucc := B.first_node ▸ B.strictMono_nodes.monotone (Fin.zero_le _)
  have h1 : B.nodes i.succ ≤ 1 :=
    B.last_node ▸ B.strictMono_nodes.monotone (Fin.le_last _)
  by_cases hi : i.val = 0
  · have hi' : i.succ < Fin.last m := by
      change i.val + 1 < m
      omega
    have hh := B.strictMono_nodes hi'
    rw [B.last_node] at hh
    linarith
  · have hi' : 0 < i.castSucc := by
      change 0 < i.val
      omega
    have hh := B.strictMono_nodes hi'
    rw [B.first_node] at hh
    linarith

end HalfPlaneModel

end LeanGeometry.Ilmanen1995
