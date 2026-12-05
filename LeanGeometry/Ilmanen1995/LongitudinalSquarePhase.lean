module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth change of longitudinal phase on a closed collar square -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology Filter
open scoped ContDiff

local notation "J" => Icc (0 : ℝ) 1
local notation "Square" => J ×ˢ J

/-- Change the longitudinal phase from the identity on the lower edge to
(k) on the upper edge while keeping the collar height unchanged. -/
@[expose] public def longitudinalPhaseBlend (k : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1-z.2)*z.1+z.2*k z.1,z.2)

/-- The longitudinal change covers the same closed square exactly.
The upper phase (k) can therefore correct the original collar phase
while preserving the lower affine chord and the parametrized side seams. -/
public theorem longitudinalPhaseBlend_closedSquare
    {k : ℝ → ℝ} (hK : ContinuousOn k J) (hMono : StrictMonoOn k J)
    (h0 : k 0 = 0) (h1 : k 1 = 1) :
    IsClosedEmbedding (fun z : ↥Square ↦ longitudinalPhaseBlend k z.val) ∧
      range (fun z : ↥Square ↦ longitudinalPhaseBlend k z.val) = Square ∧
      (∀ t : ℝ, longitudinalPhaseBlend k (t,0) = (t,0)) ∧
      (∀ t : ℝ, longitudinalPhaseBlend k (t,1) = (k t,1)) ∧
      (∀ u : ℝ, longitudinalPhaseBlend k (0,u) = (0,u) ∧
        longitudinalPhaseBlend k (1,u) = (1,u)) := by
  let A := longitudinalPhaseBlend k
  have hCk : ContinuousOn (k ∘ Prod.fst) Square :=
    hK.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hC : ContinuousOn A Square :=
    (((continuous_const.sub continuous_snd).continuousOn.mul continuous_fst.continuousOn).add
      (continuous_snd.continuousOn.mul hCk)).prodMk continuous_snd.continuousOn
  have h0' (u : ℝ) : (A (0,u)).1 = 0 := by simp [A,longitudinalPhaseBlend,h0]
  have h1' (u : ℝ) : (A (1,u)).1 = 1 := by simp [A,longitudinalPhaseBlend,h1]
  have hMono' {u : ℝ} (hu : u ∈ J) : StrictMonoOn (fun t ↦ (A (t,u)).1) J := by
    intro x hx y hy hxy
    change (1-u)*x+u*k x < (1-u)*y+u*k y
    by_cases hu₀ : u = 0
    · simpa only [hu₀,sub_zero,one_mul,zero_mul,add_zero] using hxy
    · have huPos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu₀)
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr hu.2))
        (mul_lt_mul_of_pos_left (hMono hx hy hxy) huPos)
  have hInj : Injective (fun z : ↥Square ↦ A z.val) := by
    intro x y he
    have hu := congrArg Prod.snd he
    change x.val.2 = y.val.2 at hu
    have hx := congrArg Prod.fst he
    change (A (x.val.1,x.val.2)).1 = (A (y.val.1,y.val.2)).1 at hx
    rw [← hu] at hx
    exact Subtype.ext (Prod.ext ((hMono' x.property.2).injOn x.property.1 y.property.1 hx) hu)
  let _ : CompactSpace ↥Square := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hC.domRestrict.isClosedEmbedding hInj,?_,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨q,rfl⟩
      have hMonoQ := (hMono' q.property.2).monotoneOn
      refine ⟨⟨?_,?_⟩,q.property.2⟩
      · simpa only [h0',Prod.mk.eta] using hMonoQ
          (show (0 : ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩) q.property.1 q.property.1.1
      · simpa only [h1',Prod.mk.eta] using hMonoQ q.property.1
          (show (1 : ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩) q.property.1.2
    · intro hz
      have hCt : ContinuousOn (fun t ↦ (A (t,z.2)).1) J := by
        exact hC.fst.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ ht ↦ ⟨ht,hz.2⟩)
      obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one) hCt
        (show z.1 ∈ Icc (A (0,z.2)).1 (A (1,z.2)).1 by rw [h0',h1']; exact hz.1)
      exact ⟨⟨(t,z.2),ht,hz.2⟩,Prod.ext hEq rfl⟩
  · intro t
    simp [longitudinalPhaseBlend]
  · intro t
    simp [longitudinalPhaseBlend]
  · intro u
    exact ⟨Prod.ext (h0' u) rfl,Prod.ext (h1' u) rfl⟩

private theorem longitudinalPhaseBlend_fderiv
    {k : ℝ → ℝ} {z : ℝ × ℝ} (hk : DifferentiableAt ℝ k z.1) :
    HasFDerivAt (longitudinalPhaseBlend k)
      (((1-z.2+z.2*deriv k z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (k z.1-z.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hK : HasFDerivAt (fun q : ℝ × ℝ ↦ k q.1) (deriv k z.1 • L) z := by
    have hL : deriv k z.1 • L =
        (ContinuousLinearMap.toSpanSingleton ℝ (deriv k z.1)).comp L := by
      apply ContinuousLinearMap.ext
      intro q
      simp [mul_comm]
    rw [hL]
    exact hk.hasDerivAt.hasFDerivAt.comp z L.hasFDerivAt
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ 1-q.2) (-M) z :=
    M.hasFDerivAt.const_sub 1
  have h := ((h₁.mul L.hasFDerivAt).add (M.hasFDerivAt.mul hK)).prodMk M.hasFDerivAt
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext
    · change (1-z.2+z.2*deriv k z.1)*w.1+(k z.1-z.1)*w.2 =
        (1-z.2)*w.1 + z.1*(-w.2) + (z.2*(deriv k z.1*w.1)+k z.1*w.2)
      ring
    · rfl

/-- A regular increasing upper phase makes the longitudinal change C²
with injective derivative at every point of the closed square. The
derivative normal to height zero or one is taken in the given open extension. -/
public theorem longitudinalPhaseBlend_C2 {k : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hJ : J ⊆ U) (hk : ContDiffOn ℝ 2 k U)
    (hDeriv : ∀ t ∈ J, 0 < deriv k t) :
    ContDiffOn ℝ 2 (longitudinalPhaseBlend k) (U ×ˢ (univ : Set ℝ)) ∧
      ∀ z ∈ Square, Injective (fderiv ℝ (longitudinalPhaseBlend k) z) := by
  have hC : ContDiffOn ℝ 2 (longitudinalPhaseBlend k) (U ×ˢ (univ : Set ℝ)) := by
    have hK : ContDiffOn ℝ 2 (k ∘ Prod.fst) (U ×ˢ (univ : Set ℝ)) :=
      hk.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
    exact (((contDiff_const.sub contDiff_snd).contDiffOn.mul contDiff_fst.contDiffOn).add
      (contDiff_snd.contDiffOn.mul hK)).prodMk contDiff_snd.contDiffOn
  refine ⟨hC,?_⟩
  intro z hz
  have hKD : DifferentiableAt ℝ k z.1 :=
    ((hk _ (hJ hz.1)).contDiffAt (hU.mem_nhds (hJ hz.1))).differentiableAt (by norm_num)
  rw [(longitudinalPhaseBlend_fderiv hKD).fderiv]
  have hPos : 0 < 1-z.2+z.2*deriv k z.1 := by
    by_cases hZ : z.2 = 0
    · simp [hZ]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hz.2.2)
        (mul_pos (lt_of_le_of_ne hz.2.1 (Ne.symm hZ)) (hDeriv _ hz.1))
  intro x y he
  have hs := congrArg Prod.snd he
  change x.2 = y.2 at hs
  have hf := congrArg Prod.fst he
  change (1-z.2+z.2*deriv k z.1)*x.1+(k z.1-z.1)*x.2 =
    (1-z.2+z.2*deriv k z.1)*y.1+(k z.1-z.1)*y.2 at hf
  rw [hs] at hf
  exact Prod.ext (mul_left_cancel₀ hPos.ne' (add_right_cancel hf)) hs

end LeanGeometry.Ilmanen1995
