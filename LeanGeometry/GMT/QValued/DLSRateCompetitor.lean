module

public import LeanGeometry.GMT.QValued.DLSRateFilling
public import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
import LeanGeometry.GMT.QValued.DLSApproxDiffOrthonormal
import LeanGeometry.GMT.QValued.DLSJoinTrace
import LeanGeometry.GMT.QValued.DLSTraceBall

/-! # The two-power Q-valued comparison map for Proposition 5.2 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set
open TauCeti
open scoped Topology NNReal RealInnerProductSpace

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => volume.restrict 𝓘

private theorem period_pos : 0 < 𝓛 := by positivity
local notation "𝔻" => (ball (0:ℂ) 1)
local notation "𝓡" => (Set.prod (Ioo (0:ℝ) 1) (Ioo 0 𝓛))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))

variable {n Q : ℕ} {a b : ℝ} {f u v : ℝ → Source n}
attribute [local instance] matchingMetric
variable {K L : ℕ} {α γ D : ℝ} {g : ℝ → Sym (Source n) Q}

/-- The unnormalized squared L² norm of a Q-valued angular loop. -/
@[expose] def dlsCircleMass (g : ℝ → Sym (Source n) Q) :=
  ∫ t in 𝓘, matchingDist (g t) (Sym.replicate Q 0) ^ 2

private theorem zero_sq (T : Sym (Source n) Q) :
    matchingDist T (Sym.replicate Q 0) ^ 2 = (T.val.map (fun y => ‖y‖^2)).sum := by
  have h : T = unorderedTuple (sheets T) := Subtype.ext (ofFn_sheets T).symm
  conv => lhs; rw [h,dls_matching_zero_sq]
  rw [← ofFn_sheets,Multiset.map_coe,← List.ofFn_comp',Multiset.sum_coe,List.sum_ofFn]

theorem dlsCircleMass_add {h : ℝ → Sym (Source n) K} {k : ℝ → Sym (Source n) L}
    (hh : IsCircleSobolev 2 h) (hk : IsCircleSobolev 2 k)
    (he : ∀ t ∈ 𝓘, (h t).val + (k t).val = (g t).val) :
    dlsCircleMass g = dlsCircleMass h + dlsCircleMass k := by
  have hi : IntegrableOn (fun t => matchingDist (h t) (Sym.replicate K 0)^2) 𝓘 :=
    ((continuous_dist.comp_continuousOn (hh.2.1.prodMk (continuousOn_const (c:=Sym.replicate K 0)))).pow 2).integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun t => matchingDist (k t) (Sym.replicate L 0)^2) 𝓘 :=
    ((continuous_dist.comp_continuousOn (hk.2.1.prodMk (continuousOn_const (c:=Sym.replicate L 0)))).pow 2).integrableOn_compact isCompact_Icc
  unfold dlsCircleMass
  rw [← integral_add hi hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [zero_sq,zero_sq,zero_sq,← he t ht,Multiset.map_add,Multiset.sum_add]

theorem IsCircleCover.mass (hc : IsCircleCover 2 g f) (hQ : 0 < Q) :
    dlsCircleMass g = Q * dlsLoopSq f := by
  have hh : IntegrableOn (fun t => ‖f t‖^2) 𝓘 :=
    (memLp_two_iff_integrable_sq_norm hc.2.2.2.2.1.aestronglyMeasurable).mp hc.2.2.2.2.1
  unfold dlsCircleMass dlsLoopSq
  rw [← dlsRootAngle_integral_sum hQ hh,← integral_finsetSum]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [zero_sq,← hc.2.2.2.2.2.2 t ht,Multiset.map_coe,← List.ofFn_comp',
      Multiset.sum_coe,List.sum_ofFn]
  · intro i _
    exact ((hc.sheet_continuous i).norm.pow 2).integrableOn_compact isCompact_Icc

variable [NeZero n]

theorem IsCircleCover.rate_competitor (hc : IsCircleCover 2 g f) (hQ : 0 < Q)
    (hg : HasCircleEnergy g D) (ha : 0 < α) (hγ : 0 < γ)
    (hgap : (α+γ)*Q ≤ ⌊α*Q⌋ + (1:ℝ)) :
    ∃ (F : Source 2 → Sym (Source n) Q) (e : ℝ), HasDirichletEnergy 𝔹 F e ∧
      HasSobolevTrace 𝒟 F F ∧ (∀ t ∈ 𝓘, F (dlsUnitCircle t) = g t) ∧
      (2*α+γ)*e ≤ D + α*(α+γ)*dlsCircleMass g := by
  have he := hg.unique (hc.energy hQ)
  have hmass := hc.mass hQ
  obtain ⟨_,hp,_,hu,_,hd,hv⟩ := hc
  have hab : α*Q ≤ (α+γ)*Q :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ.le) (Nat.cast_nonneg _)
  obtain ⟨ζ,G,hζ,ht,hb,hE⟩ := dls_rate_filling (by positivity) hab hgap hu hp hd
  refine ⟨_,_,dls_lemma_3_12_columns hQ hζ,dls_lemma_3_12_trace hQ hζ ht,?_,?_⟩
  · intro t ht
    rw [Function.comp_apply,dlsUnitCircle,dlsPlane.symm_apply_apply,rollDisk_circle hQ]
    have hw : (fun i : Fin Q => (ζ ∘ dlsPlane) (Complex.exp
        ((dlsRootAngle i t:ℂ) * Complex.I))) = fun i => f (dlsRootAngle i t) :=
      funext fun i => hb _ (dlsRootAngle_mem i ht)
    apply Subtype.ext
    unfold rollCircle
    simp only [hw]
    exact hv t ht
  · rw [he,hmass]
    change _ ≤ (1/Q) * dlsLoopSq (deriv f) + _
    apply (mul_le_mul_iff_right₀ (show 0 < (Q:ℝ) by positivity)).mp
    rw [mul_add (Q:ℝ),← mul_assoc (Q:ℝ) (1/Q),one_div,mul_inv_cancel₀ (by positivity),one_mul]
    linarith only [hE]

/-- Every Sobolev boundary loop admits a competitor obeying the uniform
frequency-gap estimate. -/
theorem dls_rate_competitor (hQ : 0 < Q) (hg : HasCircleEnergy g D)
    (ha : 0 < α) (hγ : 0 < γ)
    (hgap : ∀ P : ℕ, 0 < P → P ≤ Q → (α+γ)*P ≤ ⌊α*P⌋ + (1:ℝ)) :
    ∃ (F : Source 2 → Sym (Source n) Q) (e : ℝ), HasDirichletEnergy 𝔹 F e ∧
      HasSobolevTrace 𝒟 F F ∧ (∀ t ∈ 𝓘, F (dlsUnitCircle t) = g t) ∧
      (2*α+γ)*e ≤ D + α*(α+γ)*dlsCircleMass g := by
  induction Q using Nat.strong_induction_on generalizing D with
  | ind Q ih =>
    by_cases hs : IsCircleReducible 2 g
    · obtain ⟨K,L,hK,hL,hc,u,v,hu,hv,he⟩ := hs
      obtain ⟨D₁,hD₁⟩ := hu.energy
      obtain ⟨D₂,hD₂⟩ := hv.energy
      obtain ⟨F,e,hF,ht,hb,hle⟩ := ih K (by omega) hK hD₁ (fun p hp _ => hgap p hp (by omega))
      obtain ⟨G,d,hG,ht',hb',hle'⟩ := ih L (by omega) hL hD₂ (fun p hp _ => hgap p hp (by omega))
      obtain ⟨E,hE,hE'⟩ := HasDirichletEnergy.join_le (Ω:=𝒟) hF hG isBounded_ball hc
      refine ⟨_,E,hE,ht.join ht' (IsDLSLipschitzDomain.ball _ _) isBounded_ball hF.1 hG.1 hc,?_,?_⟩
      · intro t ht
        apply Subtype.ext
        rw [dlsJoin_val,hb t ht,hb' t ht,he t ht]
      · rw [hg.unique (HasCircleEnergy.add_of_split hg.1 hD₁ hD₂ hc he),dlsCircleMass_add hu hv he]
        exact (mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ 2*α+γ)).trans
          (by linarith only [hle,hle'])
    · obtain ⟨_,h,hc⟩ := (dls_circle_irreducible_iff hQ hg.1).mp ⟨hQ,hg.1,hs⟩
      exact hc.rate_competitor hQ hg ha hγ (hgap Q hQ le_rfl)

end LeanGeometry.QValued
