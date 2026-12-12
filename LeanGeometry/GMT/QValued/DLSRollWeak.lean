module

public import LeanGeometry.GMT.QValued.DLSRoll
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Weak derivatives on the punctured disk -/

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


private def identityAt (u w : ℂ → ℝ) (v : ℂ) (φ : ℂ → ℝ) : Prop :=
  (∫ z, lineDeriv ℝ φ z v • u z) = -(∫ z, φ z • w z)

private theorem identityAt.add (hu : MemLp u 2 μ) (hw : MemLp w 2 μ)
    {φ ψ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ 𝔻) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ 𝔻) (hf : identityAt u w v φ) (hg : identityAt u w v ψ) :
    identityAt u w v (φ + ψ) := by
  have hi {f : ℂ → ℝ} (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
      (hs : tsupport f ⊆ 𝔻) :
      Integrable (fun z => lineDeriv ℝ f z v • u z) ∧ Integrable (fun z => f z • w z) :=
    ⟨integrable_lineDeriv_smul_of_locallyIntegrableOn (Ω:=𝒰) (dls_ball_locallyIntegrable hu)
      ⟨f,h,hc,hs⟩ v,integrable_smul_of_locallyIntegrableOn (Ω:=𝒰)
      (dls_ball_locallyIntegrable hw) ⟨f,h,hc,hs⟩⟩
  have h₁ := hi hφ hcφ hsφ
  have h₂ := hi hψ hcψ hsψ
  have he (z : ℂ) : lineDeriv ℝ (φ + ψ) z v = lineDeriv ℝ φ z v + lineDeriv ℝ ψ z v := by
    have hf := (hφ.differentiable (by simp)) z
    have hg := (hψ.differentiable (by simp)) z
    rw [(hf.add hg).lineDeriv_eq_fderiv,hf.lineDeriv_eq_fderiv,hg.lineDeriv_eq_fderiv,
      (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv,add_apply]
  unfold identityAt at *
  simp only [he,Pi.add_apply,add_smul]
  rw [integral_add h₁.1 h₂.1,integral_add h₁.2 h₂.2,hf,hg,neg_add]

private theorem identity_on_cover {T : Type*}
    (hu : MemLp u 2 μ) (hw : MemLp w 2 μ)
    (c : T → ℂ) (b : ∀ i, ContDiffBump (c i))
    (h : ∀ i, ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ closedBall (c i) (b i).rOut → identityAt u w v ψ)
    (s : Finset T) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ 𝔻) (hs' : tsupport φ ⊆ ⋃ i ∈ s, ball (c i) (b i).rIn) :
    identityAt u w v φ := by
  classical
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    have he : φ = 0 := funext fun x => image_eq_zero_of_notMem_tsupport
      (fun hx => by simpa using hs' hx)
    rw [he]
    simp [identityAt,lineDeriv]
  | @insert i s hi ih =>
    let ρ : ℂ → ℝ := b i
    have hρ : ContDiff ℝ ∞ ρ := (b i).contDiff
    let ψ := ρ * φ
    let χ := (1 - ρ) * φ
    have hs₁ : tsupport ψ ⊆ closedBall (c i) (b i).rOut :=
      (tsupport_mul_subset_left (g:=φ) (f:=ρ)).trans_eq (b i).tsupport_eq
    have hs₂ : tsupport χ ⊆ ⋃ j ∈ s, ball (c j) (b j).rIn := by
      intro z hz
      have hz' := hs' (tsupport_mul_subset_right (f:=1-ρ) (g:=φ) hz)
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hz'
      rcases Finset.mem_insert.mp hj with rfl|hj
      · apply False.elim
        apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
        filter_upwards [isOpen_ball.mem_nhds hj'] with y hy
        change (1 - (b j) y) * φ y = 0
        rw [(b j).one_of_mem_closedBall (ball_subset_closedBall hy),sub_self,zero_mul]
      exact mem_iUnion₂.mpr ⟨j,hj,hj'⟩
    have hsψ : tsupport ψ ⊆ 𝔻 := tsupport_mul_subset_right.trans hs
    have hsχ : tsupport χ ⊆ 𝔻 := tsupport_mul_subset_right.trans hs
    have hψ : ContDiff ℝ ∞ ψ := hρ.mul hφ
    have hχ : ContDiff ℝ ∞ χ := (contDiff_const.sub hρ).mul hφ
    have hcψ : HasCompactSupport ψ := hc.mul_left
    have hcχ : HasCompactSupport χ := hc.mul_left
    have he : φ = ψ + χ := by unfold ψ χ; ring
    rw [he]
    exact identityAt.add hu hw hψ hcψ hsψ hχ hcχ hsχ (h i ψ hψ hcψ hs₁)
      (ih χ hχ hcχ hsχ hs₂)

theorem dls_weak_line_on_punctured (hu : MemLp u 2 μ) (hw : MemLp w 2 μ)
    (h : ∀ z ∈ 𝔻, z ≠ 0 → ∃ U : Opens ℂ, z ∈ (U : Set ℂ) ∧
      HasWeakLineDerivOn volume U u w v) :
    HasWeakLineDerivOn volume ⟨𝔻 \ {0},isOpen_ball.sdiff isClosed_singleton⟩ u w v := by
  apply (hasWeakLineDerivOn_iff
    ((dls_ball_locallyIntegrable hu).mono_set sdiff_subset)
    ((dls_ball_locallyIntegrable hw).mono_set sdiff_subset)).mpr
  intro φ hφ hc hs
  let T := (tsupport φ : Set ℂ)
  choose U hm hd using fun i : T => h i (hs i.property).1 (hs i.property).2
  choose r hr hr' using fun i : T => Metric.nhds_basis_closedBall.mem_iff.mp
    ((U i).isOpen.mem_nhds (hm i))
  let b (i : T) : ContDiffBump i.val := ⟨r i/2,r i,half_pos (hr i),half_lt_self (hr i)⟩
  obtain ⟨s,hsub⟩ := (show IsCompact T from hc).elim_finite_subcover
    (fun i : T => ball i.val (b i).rIn) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr _))⟩)
  refine identity_on_cover hu hw (fun i : T => i.val) b ?_ s φ hφ hc
    (hs.trans sdiff_subset) hsub
  intro i ψ hψ hcψ hsψ
  have hi := hd i
  exact (hasWeakLineDerivOn_iff hi.locallyIntegrableOn hi.locallyIntegrableOn_deriv).mp hi
    ψ hψ hcψ (hsψ.trans (hr' i))

end LeanGeometry.QValued
