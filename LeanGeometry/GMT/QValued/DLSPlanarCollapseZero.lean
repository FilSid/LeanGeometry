module

public import LeanGeometry.GMT.QValued.DLSPlanarCollapseCenter
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.DiscreteSubset

/-! # DLS Proposition 3.22. Transport of zeros to homogeneous tangents -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


variable [NeZero Q] {ρ : ℕ → ℝ}

/-- Centering is preserved under blow-up limits. -/
theorem dls_blowup_centered (hf : ∀ y, sheetBarycenter (f y) = 0)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop) (y : X) :
    sheetBarycenter (g y) = 0 := by
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp ht {y} isCompact_singleton
  have hl := sheetBarycenter_lipschitz.continuous.continuousAt.tendsto.comp
    (h.tendsto_at (mem_singleton y))
  refine tendsto_nhds_unique hl ?_
  simp only [Function.comp_def,dlsBlowup,sheetBarycenter_dilate,hf,smul_zero]
  exact tendsto_const_nhds

omit [NeZero Q] in
theorem dls_blowup_zero_limit {w : ℕ → X} (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop)
    (hw : Tendsto w atTop (𝓝 y)) (hz : ∀ᶠ j in atTop, f (x + ρ j • w j) = o) :
    g y = o := by
  refine tendsto_nhds_unique (ht.tendsto_comp hg.continuousAt hw)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [hz] with j hj
  rw [dlsBlowup,hj,dls_dilate_zero]

/-- A nonisolated zero gives a unit zero of a homogeneous tangent. -/
theorem HasDLSBlowupLimit.unit_zero (h : HasDLSBlowupLimit f x α)
    (hc : ∀ y, sheetBarycenter (f y) = 0)
    (hacc : x ∈ closure {y | y ≠ x ∧ f y = o}) :
    ∃ (g : X → Z) (w : X), IsDLSTangent g α ∧
      (∀ y, sheetBarycenter (g y) = 0) ∧ ‖w‖ = 1 ∧ g w = o := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hacc
  let r (j : ℕ) := ‖u j - x‖
  let v (j : ℕ) := (r j)⁻¹ • (u j - x)
  have hr (j) : 0 < r j := norm_pos_iff.mpr (sub_ne_zero.mpr (hu j).1)
  have hr' : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hr⟩
    simpa only [r,sub_self,norm_zero] using (ht.sub_const x).norm
  have hv (j) : v j ∈ sphere (0:X) 1 := by
    rw [mem_sphere,dist_zero_right]
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr j))]
    exact inv_mul_cancel₀ (hr j).ne'
  have he (j) : x + r j • v j = u j := by
    unfold v
    rw [smul_inv_smul₀ (hr j).ne',add_sub_cancel]
  obtain ⟨w,hw,d,hd,htd⟩ := (isCompact_sphere (0:X) 1).tendsto_subseq hv
  obtain ⟨k,g,hk,htg,hg⟩ := h.2 (r ∘ d) (hr'.comp hd.tendsto_atTop)
  refine ⟨g,w,hg,dls_blowup_centered (ρ:=r ∘ d ∘ k) hc htg,
    by simpa only [mem_sphere,dist_zero_right] using hw,?_⟩
  apply dls_blowup_zero_limit (ρ:=r ∘ d ∘ k) hg.continuous htg (htd.comp hk.tendsto_atTop)
  exact Eventually.of_forall fun j => by
    simp only [Function.comp_apply,he]
    exact (hu _).2

variable [NeZero m] [NeZero n]

theorem IsDLSCenteredMinimizer.blowup (h : IsDLSCenteredMinimizer Ω f) (hm : 2 ≤ m)
    (hx : x ∈ (Ω : Set X)) (hz : f x = o) :
    ∃ α : ℝ, 0 < α ∧ HasDLSBlowupLimit f x α := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  exact dls_blowup_at_zero hm isBounded_ball (h.minimizing hs) (h.continuousOn.mono hs)
    (convex_ball x r).isPreconnected (h.nonzero hr hs) (mem_ball_self hr) hz

/-- A unit zero of a centered tangent gives a centered tangent
invariant by translation in the corresponding direction. -/
theorem IsDLSTangent.tangent_at_unit_zero (ht : IsDLSTangent f α) (hm : 2 ≤ m)
    (hc : ∀ y, sheetBarycenter (f y) = 0) (hx : ‖x‖ = 1) (hz : f x = o) :
    ∃ (β : ℝ) (g : X → Z), 0 < β ∧ IsDLSTangent g β ∧
      (∀ y, sheetBarycenter (g y) = 0) ∧ ∀ y, ∀ s : ℝ, g (y + s • x) = g y := by
  have hD : 0 < dlsBallEnergy f 0 2 := by rw [ht.energy 2 (by norm_num)]; positivity
  have hx' : x ∈ ball (0:X) 2 := by rw [mem_ball,dist_zero_right,hx]; norm_num
  have hh : IsDLSHomogeneous f 0 2 α := by
    intro y _ s hs _
    simpa only [sub_zero,zero_add] using ht.homogeneous y s hs
  obtain ⟨β,hβ,h,hall⟩ := dls_cylindrical_blowup hm
    (ht.minimizing ⟨ball (0:X) 2,isOpen_ball⟩ isBounded_ball)
    ht.continuous.continuousOn hh hD hx' hz
  obtain ⟨r,hr⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨d,g,hd,htg,hg⟩ := h.2 r hr
  exact ⟨β,g,hβ,hg,dls_blowup_centered (ρ:=r ∘ d) hc htg,
    (hall (r ∘ d) g (hr.comp hd.tendsto_atTop) htg).2.2⟩

end LeanGeometry.QValued
