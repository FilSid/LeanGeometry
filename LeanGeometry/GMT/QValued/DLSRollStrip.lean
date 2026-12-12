module

public import LeanGeometry.GMT.QValued.DLSRollWeak
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Removing the branch point by perpendicular strips -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TauCeti InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔻" => ball (0:ℂ) 1
local notation "𝒰" => dlsUnitBall ℂ
local notation "μ" => volume.restrict 𝔻

variable {u w : ℂ → ℝ} {v : ℂ}


private theorem transverse (v : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, L v = 0 ∧ ∀ᵐ z ∂volume, L z ≠ 0 := by
  have h : ∃ L : ℂ →L[ℝ] ℝ, L v = 0 ∧ ∃ z, L z ≠ 0 := by
    by_cases hv : v.re = 0
    · exact ⟨Complex.reCLM,hv,1,by simp⟩
    exact ⟨v.re • Complex.imCLM - v.im • Complex.reCLM,by simp [mul_comm],
      Complex.I,by simpa using hv⟩
  obtain ⟨L,hL,z,hz⟩ := h
  refine ⟨L,hL,ae_iff.mpr ?_⟩
  have hn : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro h
    exact hz (LinearMap.mem_ker.mp (h.symm ▸ Submodule.mem_top))
  simpa only [not_not] using! Measure.addHaar_submodule volume _ hn

private theorem strip_integral {c : ℕ → ℂ → ℝ}
    (hc : ∀ i, Continuous (c i)) (hb : ∀ i z, |c i z| ≤ 1)
    (ht : ∀ᵐ z ∂volume, ∀ᶠ i in atTop, c i z = 1) {g : ℂ → ℝ} (hg : Integrable g) :
    Tendsto (fun i => ∫ z, c i z * g z) atTop (𝓝 (∫ z, g z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun i => (hc i).aestronglyMeasurable.mul hg.aestronglyMeasurable) hg.norm
    (fun i => Eventually.of_forall fun z => ?_) ?_
  · rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb i z)
  filter_upwards [ht] with z hz
  exact tendsto_const_nhds.congr' (hz.mono fun i hi => by simp [hi])

/-- A weak derivative in a fixed direction is unaffected by removing
the origin from the disk. The cutoffs only depend on the perpendicular
coordinate, so the product rule produces no derivative error. -/
theorem dls_weak_line_of_local_punctured (hu : MemLp u 2 μ) (hw : MemLp w 2 μ)
    (h : ∀ z ∈ 𝔻, z ≠ 0 → ∃ U : Opens ℂ, z ∈ (U : Set ℂ) ∧
      HasWeakLineDerivOn volume U u w v) : HasWeakLineDerivOn volume 𝒰 u w v := by
  have hi := dls_weak_line_on_punctured hu hw h
  apply (hasWeakLineDerivOn_iff (dls_ball_locallyIntegrable hu)
    (dls_ball_locallyIntegrable hw)).mpr
  intro φ hφ hc hs
  obtain ⟨L,hL,hL'⟩ := transverse v
  let ε (i : ℕ) := 1 / ((i:ℝ)+1)
  have hp (i) : 0 < ε i := by unfold ε; positivity
  let b (i : ℕ) : ContDiffBump (0:ℝ) := ⟨ε i/2,ε i,half_pos (hp i),half_lt_self (hp i)⟩
  let c (i : ℕ) : ℂ → ℝ := 1 - (b i ∘ L)
  have hcont (i) : ContDiff ℝ ∞ (c i) := contDiff_const.sub ((b i).contDiff.comp L.contDiff)
  have hbound (i) (z : ℂ) : |c i z| ≤ 1 := by
    change |1 - b i (L z)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (b i).le_one)]
    exact sub_le_self _ (b i).nonneg
  have ht : ∀ᵐ z ∂volume, ∀ᶠ i in atTop, c i z = 1 := by
    filter_upwards [hL'] with z hz
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hε.eventually (gt_mem_nhds (dist_pos.mpr hz))] with i hi'
    change 1 - b i (L z) = 1
    rw [(b i).zero_of_le_dist (le_of_lt hi'),sub_zero]
  have hline (i : ℕ) (z : ℂ) :
      lineDeriv ℝ (c i * φ) z v = c i z * lineDeriv ℝ φ z v := by
    have hd := (((b i).contDiff (n:=⊤)).differentiable (by simp) (L z)).hasFDerivAt.comp z
      L.hasFDerivAt
    have hf := (hφ.differentiable (by simp) z).hasFDerivAt
    have he := ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).sub hd).mul hf
    change lineDeriv ℝ (((fun _ : ℂ => (1:ℝ)) - (b i ∘ L)) * φ) z v = _
    rw [(he.hasLineDerivAt v).lineDeriv,(hf.hasLineDerivAt v).lineDeriv]
    simp only [add_apply,smul_apply,sub_apply,ContinuousLinearMap.comp_apply,hL,
      map_zero,zero_apply,smul_eq_mul,sub_zero,mul_zero,add_zero]
    rfl
  have hstep (i : ℕ) :
      (∫ z, c i z * (lineDeriv ℝ φ z v • u z)) = -(∫ z, c i z * (φ z • w z)) := by
    have hzero : (0:ℂ) ∉ tsupport (c i * φ) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      have h₀ : L 0 ∈ ball 0 (b i).rIn := by rw [map_zero];exact mem_ball_self (b i).rIn_pos
      filter_upwards [L.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds h₀)] with z hz
      change (1 - b i (L z)) * φ z = 0
      rw [(b i).one_of_mem_closedBall (ball_subset_closedBall hz),sub_self,zero_mul]
    have he := (hasWeakLineDerivOn_iff hi.locallyIntegrableOn hi.locallyIntegrableOn_deriv).mp hi
      _ ((hcont i).mul hφ) hc.mul_left (fun z hz =>
        ⟨hs (tsupport_mul_subset_right hz),fun he => hzero (he ▸ hz)⟩)
    change (∫ z, lineDeriv ℝ (c i * φ) z v • u z) = _ at he
    simp_rw [hline] at he
    simpa only [smul_eq_mul,Pi.mul_apply,mul_assoc] using he
  have h₁ := strip_integral (fun i => (hcont i).continuous) hbound ht
    (integrable_lineDeriv_smul_of_locallyIntegrableOn (Ω:=𝒰) (dls_ball_locallyIntegrable hu)
      ⟨φ,hφ,hc,hs⟩ v)
  have h₂ := strip_integral (fun i => (hcont i).continuous) hbound ht
    (integrable_smul_of_locallyIntegrableOn (Ω:=𝒰) (dls_ball_locallyIntegrable hw)
      ⟨φ,hφ,hc,hs⟩)
  exact tendsto_nhds_unique h₁ (h₂.neg.congr' (Eventually.of_forall fun i => (hstep i).symm))

end LeanGeometry.QValued
