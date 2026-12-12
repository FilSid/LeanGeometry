module

public import LeanGeometry.GMT.QValued.DLSBlowupAscoli
public import LeanGeometry.GMT.QValued.DLSMinCompact
import LeanGeometry.GMT.QValued.DLSPoincareDomain

/-! # Compact convergence of the energies and heights of rescaled maps -/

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

/-- Uniform convergence on a bounded open set and uniform energy bounds
imply the weak convergence in DLS Definition 2.9. -/
theorem dls_weak_of_uniform (hb : IsBounded (Ω : Set X)) (hg : Continuous g)
    {M : ℝ} {d : ℕ → ℝ} (hu : ∀ j, HasDirichletEnergy Ω (u j) (d j))
    (hd : ∀ j, d j ≤ M) (ht : TendstoUniformlyOn u g atTop (Ω : Set X)) :
    DLSWeakConvergence Ω 2 u g := by
  let : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : MeasurableSpace (Sym (Source n) Q) := borel _
  let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  have hmeas := hg.measurable.aemeasurable (μ := μΩ)
  have hp (T : Sym (Source n) Q) : MemLp (fun z => matchingDist (g z) T) 2 μΩ := by
    have hc : Continuous (fun z => matchingDist (g z) T) := hg.dist continuous_const
    obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hz => hC _ (subset_closure hz))
  have hl : Tendsto (fun j => eLpNorm (fun z => matchingDist (u j z) (g z)) 2 μΩ)
      atTop (𝓝 0) := by
    let A := (μΩ) univ ^ (1 / (2:ℝ≥0∞).toReal)
    have hA : A ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (measure_ne_top μΩ univ)).ne
    have he : Tendsto (fun t : ℝ => ENNReal.ofReal t * A) 𝓝₊ (𝓝 0) := by
      have h0 := (ENNReal.continuousAt_mul_const (b := ENNReal.ofReal 0) (Or.inl hA)).tendsto.comp
        (ENNReal.tendsto_ofReal (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)))
      simpa using! h0.mono_left (nhdsWithin_le_nhds : 𝓝₊ ≤ 𝓝 (0:ℝ))
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    have hp₀ : ∀ᶠ t in 𝓝₊, 0 < t := self_mem_nhdsWithin
    obtain ⟨δ,hδ,he'⟩ := (hp₀.and (ENNReal.tendsto_nhds_zero.mp he ε hε)).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with j hj
    have hm : AEStronglyMeasurable (fun z => matchingDist (u j z) (g z)) μΩ :=
      ((hu j).1.2.1.dist hmeas).aestronglyMeasurable
    apply le_trans (eLpNorm_mono_ae_real (g := fun _ => δ) hm ?_)
    · rw [eLpNorm_const' _ (by norm_num) ENNReal.ofNat_ne_top,
        Real.eNorm_of_nonneg (show 0 ≤ δ from le_of_lt hδ)]
      exact he'
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    change ‖dist (u j z) (g z)‖ ≤ δ
    rw [Real.norm_of_nonneg dist_nonneg,dist_comm]
    exact (hj _ hz).le
  obtain ⟨_,hG,-⟩ := dls_energy_lsc Ω.isOpen hb hu hd hmeas hp hl
  refine ⟨fun j => (hu j).1,hG.1,hl,⟨Real.sqrt M,by positivity⟩,fun j => ?_⟩
  obtain ⟨_,b,hb',he⟩ := hu j
  refine ⟨b,hb',?_⟩
  apply (ENNReal.toReal_le_toReal hb'.1.memLp_gradientSize.eLpNorm_lt_top.ne
    ENNReal.coe_ne_top).mp
  change (eLpNorm (dlsGradientSize b) 2 μΩ).toReal ≤ Real.sqrt M
  have h : dlsEnergyOn b Ω ≤ M := he.symm.trans_le (hd j)
  rw [hb'.1.energy_eq_norm_sq] at h
  exact Real.le_sqrt_of_sq_le h


/-- Tail version of Proposition 3.20 suited to rescalings whose domains
exhaust Euclidean space. -/
theorem dls_minimum_of_eventual_uniform [NeZero n] [NeZero Q]
    (hg : Continuous g) (ht : TendstoLocallyUniformly u g atTop)
    (hsR : s < R) {M : ℝ}
    (hu : ∀ᶠ j in atTop, IsDirMinimizing ⟨ball (0:X) R,isOpen_ball⟩ (u j) ∧
      dlsBallEnergy (u j) 0 R ≤ M) :
    IsDirMinimizing ⟨ball (0:X) s,isOpen_ball⟩ g ∧
      Tendsto (fun j => dlsBallEnergy (u j) 0 s) atTop (𝓝 (dlsBallEnergy g 0 s)) := by
  let W := Opens.mk (ball (0:X) R) isOpen_ball
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  let v (j : ℕ) := u (j+N)
  have hv (j : ℕ) : IsDirMinimizing W (v j) := (hN (j+N) (Nat.le_add_left N j)).1
  have hv' : TendstoUniformlyOn v g atTop (ball 0 R) := by
    have H := (tendstoLocallyUniformly_iff_forall_isCompact.mp ht (closedBall 0 R)
      (isCompact_closedBall _ _)).mono ball_subset_closedBall
    exact fun t h => (tendsto_add_atTop_nat N).eventually (H t h)
  have hw := dls_weak_of_uniform (Ω := W) isBounded_ball hg
    (fun j => (hv j).sobolev.hasBallEnergy) (fun j => (hN (j+N) (Nat.le_add_left N j)).2) hv'
  obtain ⟨h₁,h₂⟩ := hw.minimizing_ball_energy hv (closedBall_subset_ball (x := 0) hsR)
  exact ⟨h₁,(tendsto_add_atTop_iff_nat N).mp h₂⟩

/-- Height passes to a locally uniform limit through the angular integral. -/
theorem dls_height_tendsto (hg : Continuous g) (ht : TendstoLocallyUniformly u g atTop)
    (hsR : s < R) (hs : 0 < s)
    (hu : ∀ᶠ j in atTop, ContinuousOn (u j) (ball 0 R)) :
    Tendsto (fun j => dlsHeight (u j) 0 s) atTop (𝓝 (dlsHeight g 0 s)) := by
  let p (θ : S) : X := 0 + s • (θ:X)
  have cp : Continuous p := by unfold p; fun_prop
  have hp (θ) : p θ ∈ closedBall 0 s := mem_closedBall.mpr (dls_dist_polar 0 hs.le θ).le
  let P := Sym.replicate Q (0 : Source n)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:X) s).exists_bound_of_continuousOn
    (hg.dist (continuous_const (y := P))).continuousOn
  have he := tendstoLocallyUniformly_iff_forall_isCompact.mp ht (closedBall 0 s)
    (isCompact_closedBall _ _)
  have h : Tendsto (fun j => ∫ θ : S, dist (u j (p θ)) P ^ 2 ∂σ)
      atTop (𝓝 (∫ θ : S, dist (g (p θ)) P ^ 2 ∂σ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1+C)^2)
    · filter_upwards [hu] with j hj
      exact (((hj.comp_continuous cp (fun _ => closedBall_subset_ball hsR (hp _))).dist
        continuous_const).pow 2).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp he 1 one_pos] with j hj
      filter_upwards with θ
      have hb := hj (p θ) (hp θ)
      have hc' : dist (g (p θ)) P ≤ C := (le_abs_self _).trans (hC _ (hp θ))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ dist_nonneg
      rw [dist_comm] at hb
      exact (dist_triangle _ _ _).trans (add_le_add hb.le hc')
    · exact integrable_const _
    · filter_upwards with θ
      exact ((he.tendsto_at (hp θ)).dist tendsto_const_nhds).pow _
  exact h.const_mul _

end LeanGeometry.QValued
