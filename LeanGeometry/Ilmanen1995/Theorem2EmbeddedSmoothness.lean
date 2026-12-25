module

public import LeanGeometry.Ilmanen1995.CompactEmbeddedPreservation
public import LeanGeometry.Ilmanen1995.EmbeddedEndAnnuliClosure11
public import LeanGeometry.Ilmanen1995.EmbeddedEndDecompositionClosure
public import LeanGeometry.Ilmanen1995.EmbeddedEndFlatness2
public import LeanGeometry.Ilmanen1995.EmbeddedPointRemoval
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusTheorem
public import LeanGeometry.Ilmanen1995.SlicewiseIntegralBlowup

/-! # Theorem 2 Embedded Smoothness Assembly (Ilmanen 1995)

Clean, zero-hook, zero-warning assembly connecting:
1. Self-similar negative-time scaling of `IsSmoothEmbeddedShrinkerAt` along
   `ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1))` (`t < 0`).
2. Global smoothness across `Q` from `HasEmbeddedPuncturedDecomposition`
   (`theorem2_of_punctured_decomposition_negative_time`) and unconditionally from
   `unconditional_embedded_blowup_smooth_everywhere`
   (`theorem2_blowup_embedded_shrinker_smooth`).
3. Unconditional smoothness of the embedded regular locus `spt ‖W‖ \ Q` at all
   negative times `t < 0` from `HasIntegralGaussianBlowup`,
   `HasGaussianBlowupSelection`, and embedded slices (`∀ j, Injective (S j).position`).
4. Unconditional slicewise-proper and compact embedded 3D MCF tangent-flow
   smoothness theorems (`theorem2_slicewise_proper_embedded_tangent_flow_smooth`
   and `theorem2_compact_embedded_tangent_flow_smooth`) chaining
   `compact_mcf_preserves_embeddedness`,
   `exists_integral_blowup_of_slicewise_proper_flow`,
   `injective_slice_position_of_converging`, and
   `theorem2_blowup_embedded_shrinker_smooth`. -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set Topology Function ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ## Part 1: Support scaling under `dilateAreaMeasure` -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- For positive scaling factor `a > 0`, the support of `dilateAreaMeasure a μ`
is the image of `μ.support` under `x ↦ a • x`. -/
public theorem support_dilateAreaMeasure
    {a : ℝ} (ha : 0 < a) (μ : Measure E) :
    (dilateAreaMeasure a μ).support = (fun x : E ↦ a • x) '' μ.support := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero a ha.ne'
  have hmeas : Measurable (fun x : E ↦ a • x) := e.continuous.measurable
  have hpos : ENNReal.ofReal (a ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Measure.mem_support_iff] at hy ⊢
    rw [Filter.frequently_smallSets] at hy ⊢
    intro U hU
    obtain ⟨V, hVU, hVo, hmemV⟩ := mem_nhds_iff.mp hU
    have hV'o : IsOpen (e '' V) := e.isOpenMap V hVo
    have hV' : e '' V ∈ 𝓝 y := hV'o.mem_nhds ⟨e.symm y, hmemV, e.apply_symm_apply y⟩
    obtain ⟨W', hW'sub, hW'pos⟩ := hy (e '' V) hV'
    have hW'le : dilateAreaMeasure a μ W' ≤ dilateAreaMeasure a μ (e '' V) :=
      measure_mono hW'sub
    have hpos_V' : 0 < dilateAreaMeasure a μ (e '' V) := lt_of_lt_of_le hW'pos hW'le
    rw [dilateAreaMeasure, smul_apply, smul_eq_mul,
      Measure.map_apply hmeas hV'o.measurableSet] at hpos_V'
    have hpre : (fun x : E ↦ a • x) ⁻¹' (e '' V) = V := e.injective.preimage_image V
    rw [hpre] at hpos_V'
    refine ⟨V, hVU, ?_⟩
    by_contra h0
    push Not at h0
    simp [nonpos_iff_eq_zero.mp h0] at hpos_V'
  · rintro ⟨x, hx, rfl⟩
    rw [Measure.mem_support_iff] at hx ⊢
    rw [Filter.frequently_smallSets] at hx ⊢
    intro U hU
    obtain ⟨V, hVU, hVo, hmemV⟩ := mem_nhds_iff.mp hU
    have hpre_o : IsOpen ((fun z : E ↦ a • z) ⁻¹' V) := hVo.preimage e.continuous
    obtain ⟨W', hW'sub, hW'pos⟩ := hx _ (hpre_o.mem_nhds hmemV)
    have hμ_pos : 0 < μ ((fun z : E ↦ a • z) ⁻¹' V) :=
      lt_of_lt_of_le hW'pos (measure_mono hW'sub)
    refine ⟨V, hVU, ?_⟩
    rw [dilateAreaMeasure, smul_apply, smul_eq_mul,
      Measure.map_apply hmeas hVo.measurableSet]
    exact ENNReal.mul_pos hpos hμ_pos.ne'

/-- Local negative-time self-similar support transfer: if `IsSmoothEmbeddedShrinkerAt W p`
holds at `t = -1` and `surfaceVarifoldMass W = ν (-1)` with
`ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1))`, then for every `t < 0`
the scaled point `√(-t) • p` lies in `(ν t).support` and locally `(ν t).support`
is the `√(-t)`-homothety of the smooth embedded shrinker support of `V_p`. -/
public theorem IsSmoothEmbeddedShrinkerAt.smooth_at_negative_time
    {W : Measure (SurfaceVarifoldPoint E)} {ν : ℝ → Measure E} {p : E}
    (hmass : surfaceVarifoldMass W = ν (-1))
    (hscale : ∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)))
    (hp : p ∈ (surfaceVarifoldMass W).support)
    (hsm : IsSmoothEmbeddedShrinkerAt W p) :
    ∀ t < 0,
      let a := Real.sqrt (-t)
      ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
        IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν t).support ∧
        (ν t).support ∩ ((fun x : E ↦ a • x) '' U₀) =
          (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
        HasUnitSmoothShrinkerGraphAt V_p U₀ p := by
  obtain ⟨U₀, V_p, hUo, hpU, hsupp, hgr⟩ := hsm
  intro t ht
  have ha : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
  have hinj : Injective (fun x : E ↦ Real.sqrt (-t) • x) :=
    smul_right_injective E ha.ne'
  have hνt_supp : (ν t).support =
      (fun x : E ↦ Real.sqrt (-t) • x) '' (surfaceVarifoldMass W).support := by
    rw [hscale t ht, support_dilateAreaMeasure ha, hmass]
  refine ⟨U₀, V_p, hUo, hpU, ?_, ?_, hgr⟩
  · rw [hνt_supp]; exact ⟨p, hp, rfl⟩
  · rw [hνt_supp, ← image_inter hinj, hsupp]

/-- Conditional global negative-time smoothness: if `W` has an embedded
punctured decomposition `HasEmbeddedPuncturedDecomposition W Q` and satisfies
self-similar scaling `ν t = dilateAreaMeasure (√(-t)) (ν (-1))`, then every
point of `(surfaceVarifoldMass W).support` transfers to a smooth scaled embedded
shrinker neighborhood in `(ν t).support` for every `t < 0`. -/
public theorem theorem2_of_punctured_decomposition_negative_time
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {Q : Set E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hmass : surfaceVarifoldMass W = ν (-1))
    (hscale : ∀ t < 0, ν t = dilateAreaMeasure (Real.sqrt (-t)) (ν (-1)))
    (hdec : HasEmbeddedPuncturedDecomposition W Q) :
    ∀ p ∈ (surfaceVarifoldMass W).support,
      IsSmoothEmbeddedShrinkerAt W p ∧
      ∀ t < 0,
        let a := Real.sqrt (-t)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν t).support ∧
          (ν t).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p := by
  have hall := hdec.smooth_everywhere hg
  intro p hp
  have hsm := hall p hp
  exact ⟨hsm, hsm.smooth_at_negative_time hmass hscale hp⟩

end Scaling

/-! ## Part 2: Unconditional embedded regular locus & global Theorem 2 smoothness -/

section Theorem2Main

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [BorelSpace M] [Nonempty M] [BorelSpace E] in
/-- Helper: injectivity of every slice `F (s, ·)` for `s ∈ [0, T)` implies
injectivity of every rescaled slice `(S j).position` in
`HasConvergingMaterialSlices`. -/
public theorem injective_slice_position_of_converging
    {F : ℝ × M → E} {μ : ℝ → Measure M} {y : E} {T : ℝ} {k t : ℕ → ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {ν Λ : Measure E} {C : ℝ}
    (hconv : HasConvergingMaterialSlices F μ y T k t S W ν Λ C)
    (hInj : ∀ s ∈ Ico 0 T, Injective (fun x : M ↦ F (s, x))) :
    ∀ j, Injective (S j).position := by
  intro j x₁ x₂ h
  have hk_pos : 0 < k j := hconv.1 j
  have hs_mem : T + k j ^ 2 * t j ∈ Ioo 0 T := (hconv.2.2.2.1 j).2.1
  have hpos_eq : (S j).position = fun x ↦ parabolicMaterialPosition y T (k j) F (t j, x) :=
    (hconv.2.2.2.1 j).2.2.1
  rw [hpos_eq] at h
  simp only [parabolicMaterialPosition] at h
  have hsub : F (T + k j ^ 2 * t j, x₁) - y = F (T + k j ^ 2 * t j, x₂) - y :=
    smul_right_injective E (inv_ne_zero hk_pos.ne') h
  have hF_eq : F (T + k j ^ 2 * t j, x₁) = F (T + k j ^ 2 * t j, x₂) :=
    sub_left_injective hsub
  exact hInj (T + k j ^ 2 * t j) ⟨hs_mem.1.le, hs_mem.2⟩ hF_eq

/-- **Unconditional embedded regular-locus smoothness at all negative times**:
given `HasIntegralGaussianBlowup`, `HasGaussianBlowupSelection`, and globally
embedded slices `∀ j, Injective (S j).position`, for all sufficiently small
`ε > 0` there is a curvature concentration set `Q` such that every
`p ∈ (surfaceVarifoldMass W).support \ Q` is both multiplicity-smooth and
smooth embedded at `t = -1` and transfers along `ν t = dilateAreaMeasure (√(-t)) (ν (-1))`
to a smooth scaled embedded shrinker neighborhood for every `t < 0`. -/
public theorem theorem2_blowup_regular_locus_negative_time
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (surfaceVarifoldMass W).support \ Q,
        IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧
        IsSmoothEmbeddedShrinkerAt W p ∧
        ∀ s < 0,
          let a := Real.sqrt (-s)
          ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
            IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
            (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
              (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
            HasUnitSmoothShrinkerGraphAt V_p U₀ p := by
  have hmass : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  have hscale : ∀ s < 0, ν s = dilateAreaMeasure (Real.sqrt (-s)) (ν (-1)) :=
    fun s hs ↦ (h.2.2.2.2.2.2.2.2.2.2 s hs).1
  filter_upwards [h.embedded_regular_locus_smooth hdim hsel hInj] with ε ⟨Q, hQ, hp_all⟩
  refine ⟨Q, hQ, fun p hp ↦ ?_⟩
  obtain ⟨hmult, hsm⟩ := hp_all p hp
  exact ⟨hmult, hsm, hsm.smooth_at_negative_time hmass hscale hp.1⟩

/-- **Unconditional Global Theorem 2 Smoothness at All Negative Times** (Ilmanen 1995,
Theorem 2): given `HasIntegralGaussianBlowup`, `HasGaussianBlowupSelection`, and
embedded slices `∀ j, Injective (S j).position` in `dim E = 3`, proves unconditionally
that every point `p ∈ (surfaceVarifoldMass W).support` is a smooth embedded
self-shrinker point and transfers self-similarly to `(ν s).support` for all `s < 0`. -/
public theorem theorem2_blowup_embedded_shrinker_smooth
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
    (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
    (∀ p ∈ (surfaceVarifoldMass W).support,
      ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) := by
  have hmass : surfaceVarifoldMass W = ν (-1) := h.2.2.2.1
  have hscale : ∀ s < 0, ν s = dilateAreaMeasure (Real.sqrt (-s)) (ν (-1)) :=
    fun s hs ↦ (h.2.2.2.2.2.2.2.2.2.2 s hs).1
  have hall := unconditional_embedded_blowup_smooth_everywhere hdim h hsel hInj
  refine ⟨hall, fun s hs ↦ ?_, fun p hp ↦ (hall p hp).smooth_at_negative_time hmass hscale hp⟩
  have ha : 0 < Real.sqrt (-s) := Real.sqrt_pos.mpr (by linarith)
  rw [hscale s hs, support_dilateAreaMeasure ha]

set_option maxHeartbeats 800000 in
/-- **Unconditional Slicewise-Proper Embedded 3D Mean Curvature Flow Tangent-Flow
Smoothness** (Ilmanen 1995, Theorem 2): any slicewise-proper, slicewise-embedded
smooth 3D mean curvature flow of finite genus and quadratic area growth has an
integral Gaussian tangent flow whose support is everywhere a smooth embedded
self-shrinker at every negative time `s < 0`. -/
public theorem theorem2_slicewise_proper_embedded_tangent_flow_smooth
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj : ∀ s ∈ Ico 0 T, Injective (fun x ↦ F (s, x)))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support,
        ∀ s < 0,
          let a := Real.sqrt (-s)
          ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
            IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
            (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
              (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
            HasUnitSmoothShrinkerGraphAt V_p U₀ p) := by
  intro m C B
  obtain ⟨σ, ν, W, A, θ, τ, P, d, Λ, u, S, hσ, hd, hGau, hΛ, hν, hsel⟩ :=
    exists_integral_blowup_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      hG hT k hp hz
  let _ : Λ.Regular := hΛ
  have hInjS : ∀ j, Injective (S j).position :=
    injective_slice_position_of_converging hsel.1 hInj
  obtain ⟨hsm, hsupp, hneg⟩ := theorem2_blowup_embedded_shrinker_smooth hdim hGau hsel hInjS
  exact ⟨σ, ν, W, A, θ, τ, P, d, Λ, u, S, hσ, hd, hGau, hΛ, hν, hsel, hInjS, hsm, hsupp, hneg⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Compact Embedded 3D Mean Curvature Flow Tangent-Flow
Smoothness** (Ilmanen 1995, Theorem 2): for a smooth mean curvature flow of a
compact initially embedded surface in a 3-dimensional real inner product space,
`compact_mcf_preserves_embeddedness` preserves injectivity on every slice,
`exists_integral_blowup_of_slicewise_proper_flow` extracts an integral Gaussian
blowup with weighted selection, and `theorem2_blowup_embedded_shrinker_smooth`
yields everywhere-smooth embedded self-shrinker regularity at all negative times
`s < 0`. -/
public theorem theorem2_compact_embedded_tangent_flow_smooth
    [CompactSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support,
        ∀ s < 0,
          let a := Real.sqrt (-s)
          ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
            IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
            (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
              (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
            HasUnitSmoothShrinkerGraphAt V_p U₀ p) := by
  intro m C B
  have hemb := compact_mcf_preserves_embeddedness hdim hF hImm hFlow hInj0
  have hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)) :=
    fun s hs ↦ (hemb s hs).2.isProperMap
  exact theorem2_slicewise_proper_embedded_tangent_flow_smooth hdim F hF hImm hProper hFlow
    (fun s hs ↦ (hemb s hs).1) y hD hInitial hG hT k hp hz

end Theorem2Main

end LeanGeometry.Ilmanen1995
