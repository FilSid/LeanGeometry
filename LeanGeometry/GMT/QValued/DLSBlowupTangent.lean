module

public import LeanGeometry.GMT.QValued.DLSBlowupCompact

/-! # The locally uniform limit is an entire homogeneous minimizer -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {α β : ℝ}
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {u : ℕ → Source m → Sym (Source n) Q}

variable {ρ : ℕ → ℝ}
local notation "γ" => ((m:ℝ)-2+2*α)

/-- The properties of a normalized tangent map from DLS Theorem 3.19,
including its energy and frequency on every centered ball. -/
structure IsDLSTangent (g : X → Sym (Source n) Q) (α : ℝ) : Prop where
  continuous : Continuous g
  center : g 0 = Sym.replicate Q 0
  unit_energy : HasDirichletEnergy (ball (0:X) 1) g 1
  minimizing : ∀ U : Opens X, IsBounded (U : Set X) → IsDirMinimizing U g
  energy : ∀ s : ℝ, 0 < s → dlsBallEnergy g 0 s = s ^ ((m:ℝ)-2+2*α)
  frequency : ∀ s : ℝ, 0 < s → dlsFrequency g 0 s = α
  homogeneous : ∀ y : X, ∀ t : ℝ, 0 < t → g (t • y) = dilate (t ^ α) (g y)

/-- Formula (b) of Theorem 3.19 including the origin. -/
theorem IsDLSTangent.ray (h : IsDLSTangent g α) (y : X) :
    g y = dilate (‖y‖ ^ α) (g (‖y‖⁻¹ • y)) := by
  by_cases hy : y = 0
  · simp only [hy,smul_zero,h.center,dls_dilate_zero]
  have he := h.homogeneous (‖y‖⁻¹ • y) ‖y‖ (norm_pos_iff.mpr hy)
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)] at he

variable [NeZero m] [NeZero n] [NeZero Q]

/-- For each fixed ball, energy convergence and minimality of the
limit follow by Proposition 3.20 applied after removing finitely many terms. -/
theorem dlsBlowup_limit_ball (hm : 2 ≤ m)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ha : 0 < α) (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α))
    (hρ : Tendsto ρ atTop 𝓝₊) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop)
    (hs : 0 < s) :
    IsDirMinimizing ⟨ball (0:X) s,isOpen_ball⟩ g ∧ dlsBallEnergy g 0 s = s ^ γ := by
  have hs' := lt_add_one s
  have hp := hs.trans hs'
  have h := (dlsBlowup_energy_tendsto hm hmin hc hR hD ha hi hp).comp hρ
  obtain ⟨hmin',he⟩ := dls_minimum_of_eventual_uniform hg ht hs'
    (M := (s+1)^γ+1) (by
      filter_upwards [hρ.eventually (dlsBlowup_eventually hmin hc hR hD hp),
        h.eventually (gt_mem_nhds (lt_add_one _))] with j hj hj' using ⟨hj.1,hj'.le⟩)
  exact ⟨hmin',tendsto_nhds_unique he
    ((dlsBlowup_energy_tendsto hm hmin hc hR hD ha hi hs).comp hρ)⟩

/-- Identification of any locally uniform blow-up limit at the origin
of the rescaled coordinates. -/
theorem dlsBlowup_tangent (hm : 2 ≤ m)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ha : 0 < α) (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α))
    (hρ : Tendsto ρ atTop 𝓝₊) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop) :
    IsDLSTangent g α := by
  have hball := fun s hs => dlsBlowup_limit_ball hm hmin hc hR hD ha hi hρ hg ht (s := s) hs
  have hpos (s : ℝ) (hs : 0 < s) : 0 < dlsHeight g 0 s := by
    have hD' : 0 < dlsBallEnergy g 0 s := (hball s hs).2.symm ▸ Real.rpow_pos_of_pos hs _
    exact dls_height_pos_of_energy isBounded_ball
      (hball (s+1) (hs.trans (lt_add_one s))).1 hg.continuousOn Subset.rfl
      ⟨hs,lt_add_one _⟩ hD'
  have hfreq (s : ℝ) (hs : 0 < s) : dlsFrequency g 0 s = α := by
    have hE := (dlsBlowup_energy_tendsto hm hmin hc hR hD ha hi hs).comp hρ
    rw [← (hball s hs).2] at hE
    have hs' := lt_add_one s
    have hH := dls_height_tendsto hg ht hs' hs ((hρ.eventually
      (dlsBlowup_eventually hmin hc hR hD (hs.trans hs'))).mono fun _ h => h.2)
    exact tendsto_nhds_unique ((hE.const_mul s).div hH (hpos s hs).ne')
      ((dlsBlowup_frequency_tendsto hmin hR hD hi hs).comp hρ)
  refine ⟨hg,?_,?_,?_,fun s hs => (hball _ hs).2,hfreq,?_⟩
  · have h := tendstoLocallyUniformly_iff_forall_isCompact.mp ht {0} isCompact_singleton
    exact tendsto_nhds_unique (h.tendsto_at (mem_singleton (0:X)))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (dlsBlowup_center hz (ρ j)).symm))
  · have h := (hball 1 one_pos).1.sobolev.hasBallEnergy
    rwa [(hball 1 one_pos).2,Real.one_rpow] at h
  · intro U hb
    obtain ⟨r,hr⟩ := hb.subset_ball 0
    have hs : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact (hball _ hs).1.mono isBounded_ball (hr.trans (ball_subset_ball (le_max_right 1 r)))
  intro y t ht'
  let s := max (dist y 0) (dist (t • y) 0) + 1
  have hy : dist y 0 < s := (le_max_left _ _).trans_lt (lt_add_one _)
  have hy' : dist (t • y) 0 < s := (le_max_right _ _).trans_lt (lt_add_one _)
  have hs := dist_nonneg.trans_lt hy
  have hhom := dls_homogeneous_of_frequency isBounded_ball (hball _ hs).1 hg.continuousOn
    hs Subset.rfl (fun r hr => hpos r hr.1) (fun r hr => hfreq r hr.1)
  simpa only [sub_zero,zero_add] using hhom y (mem_ball.mpr hy) t ht'
    (by simpa only [sub_zero,zero_add,mem_ball] using hy')

end LeanGeometry.QValued
