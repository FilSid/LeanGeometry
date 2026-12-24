module

import LeanGeometry.Ilmanen1995.IntegralWeakAreaBlowup
import LeanGeometry.Ilmanen1995.SpatialLimitPlanes

/-! # Integer multiplicity and all marked spatial tangents from the flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

-- All original input data, with no integer, tangent or curvature limits supplied.
example
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hSmooth : ∀ s ∈ Ico 0 T, ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Ico 0 T, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      μ 0 {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (y : E) {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T) (fun t ↦ (μ t).map (fun x ↦ F (t,x))) y T ν) :
    ∃ W : Measure (SurfaceVarifoldPoint E), IsWeakStaticSurfaceShrinker W ∧
      surfaceVarifoldMass W = ν (-1) ∧
      ∀ t < 0, ∃ V, IsIntegralSurfaceVarifold V ∧ surfaceVarifoldMass V = ν t ∧
        ∀ x ∈ (ν t).support, ∃ n : ℕ, 0 < n ∧
          Tendsto (fun s : ℝ ↦ (ν t).real (Metric.ball x s) / (Real.pi*s^2))
            (𝓝[>] 0) (𝓝 (n : ℝ)) ∧
          ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
            (∃ (φ : ℕ → ℕ) (C : Measure (SurfaceVarifoldPoint E)),
              StrictMono φ ∧ C.Regular ∧
              VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r (φ i)) V)
                atTop C ∧ IsIntegralPlaneSum C n) ∧
            ∀ C : Measure (SurfaceVarifoldPoint E), C.Regular →
              VagueMeasureTendsto (fun i ↦ parabolicSurfaceVarifoldRescale x (r i) V) atTop C →
              ∃ (A : Finset (SurfacePlane E)) (m : SurfacePlane E → ℕ),
                (∀ Q, 0 < m Q ↔ Q ∈ A) ∧
                C = ∑ Q ∈ A, (m Q : ℝ≥0∞) • Q.markedArea ∧ n = ∑ Q ∈ A, m Q := by
  obtain ⟨W,_,_,_,_,hs,hm,_,_,_,_,hd⟩ :=
    IsWeakAreaBlowupAt.exists_integral_weakStaticSurfaceShrinker
      hI hT hWin a hCover hChart ha p hp hInv F hFM hTrack hF hSmooth hFrame hFlow μ hμ
      hD hInitial hG y hWeak
  refine ⟨W,hs,hm,fun t ht ↦ ?_⟩
  obtain ⟨_,he,hi,hp⟩ := hd t ht
  refine ⟨_,hi,he,fun x hx ↦ ?_⟩
  rw [← he] at hx ⊢
  obtain ⟨⟨n,hn,hθ⟩,hl,ha⟩ := hp x hx
  rw [hθ] at hl ha
  refine ⟨n,hn,hl,fun r hr hz ↦ ⟨(ha r hr hz).1,fun C hC hv ↦ ?_⟩⟩
  obtain ⟨A,m,hA,hV,heq⟩ := (ha r hr hz).2 C hC hv
  exact ⟨A,m,hA,hV,Nat.cast_injective (R := ℝ) heq⟩

-- A fractional flat limit with the stated curvature bound is impossible.
example (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    (P : SurfacePlane E) {K : ℝ}
    (hk : ∀ᶠ i in atTop, (S i).curvatureEnergyMeasure.real (Metric.closedBall (0:E) 5) ≤ K) :
    ¬VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop
      ((ENNReal.ofReal (3/2) • P.area).map (fun z ↦ (z,P))) := by
  intro hv
  obtain ⟨n,hn⟩ := exists_nat_of_vague_flat_limit_of_bounded_curvature
    S h3 P (by norm_num) hv hk
  have h1 : 1 < n := by exact_mod_cast (show (1:ℝ) < n by rw [← hn]; norm_num)
  have h2 : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by rw [← hn]; norm_num)
  omega

-- The flat-carrier argument can also be invoked without an equation for W.
example {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ}
    {τ : A → SurfacePlane E} (hg : HasSurfaceTangentGraph W A θ τ)
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {Λ : Measure E} (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ) :
    (∀ x ∈ A, ∃ n : ℕ, 0 < n ∧ θ x = n) ∧
    ∀ t < 0, IsIntegralSurfaceVarifold (weakShrinkerDilatedVarifold W t) := by
  obtain ⟨hi,hw⟩ := hg.integral_of_vague_curvature S h3 hV hΛ
  exact ⟨hi,fun _ h ↦ hw.weakShrinkerDilatedVarifold h⟩

-- Keep the given sequence. The limits below precede normalization to
-- time −1. The same indices work for every choice of tolerance ε.
set_option maxHeartbeats 1000000 in
example
    [LocallyCompactSpace M] [SecondCountableTopology E]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hSmooth : ∀ s ∈ Ico 0 T, ContMDiff mod 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Ico 0 T, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      μ 0 {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hGenus : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤)
    (y : E) {ν : ℝ → Measure E}
    (scales : ℕ → ℝ) (hpos : ∀ j, 0 < scales j) (hzero : Tendsto scales atTop (𝓝 0))
    (hν : ∀ t < 0, (ν t).Regular ∧ IsFiniteMeasureOnCompacts (ν t) ∧
      (∀ᶠ j in atTop, T + scales j ^ 2 * t ∈ Ico 0 T) ∧
      VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (scales j)
        (fun s ↦ (μ s).map (fun x ↦ F (s,x))) t) atTop (ν t)) :
    let g : ℝ := ((materialTwiceCappedGenus ∞ (univ : Set M)).toNat : ℝ) / 2
    let N := (ν (-1)).support
    let C := gaussianBallGrowthConstant * D
    ∃ (σ : ℕ → ℕ) (s : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E)
      (Λ : Measure E) (θ : E → ℝ),
      StrictMono σ ∧ Tendsto s atTop (𝓝 (-1)) ∧ Λ.Regular ∧ Λ.support ⊆ N ∧
      UpperSemicontinuous θ ∧
      (∀ x ∈ N, ∃ n : ℕ, 0 < n ∧ θ x = n ∧ Tendsto
        (fun a : ℝ ↦ (ν (-1)).real (Metric.ball x a)/(Real.pi*a^2)) (𝓝[>] 0) (𝓝 (n : ℝ))) ∧
      (∀ j, T + scales (σ j)^2 * s j ∈ Ioo 0 T ∧
        (S j).position = (fun x ↦ (scales (σ j))⁻¹ • (F (T + scales (σ j)^2 * s j,x)-y)) ∧
        (S j).area = ENNReal.ofReal ((scales (σ j))⁻¹^2) • μ (T + scales (σ j)^2 * s j)) ∧
      VagueMeasureTendsto (fun j ↦ (S j).area.map (S j).position) atTop (ν (-1)) ∧
      VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ ∧
      TendstoLocallyHausdorff (fun j ↦ range (S j).position) N ∧
      ∀ ε : ℝ, 0 < ε → ∃ Q : Set E, IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ N ∧
        (∀ R : ℝ, 0 < R → ((Q ∩ Metric.ball 0 R).ncard : ℝ) ≤
          ((96*C + 1)/ε^2) * (R^2 + 1 + 16*Real.pi*g)) ∧
        ∀ x ∈ N \ Q, ∀ R : ℝ, ‖x‖ < R → ∃ r : ℝ, 0 < r ∧ r ≤ ε/R ∧
          Metric.closedBall x r ⊆ Metric.ball 0 R \ Q ∧
          Λ (Metric.closedBall x r) < ENNReal.ofReal (ε^2) ∧
          ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x r) <
            ENNReal.ofReal (ε^2) := by
  intro g N C
  have hG := (ENat.natCast_toNat hGenus).ge
  have hC : 0 ≤ C := by dsimp [C,gaussianBallGrowthConstant]; positivity
  obtain ⟨W,_,θ,_,_,hw,hm,hg,_,hi,ht,_,Λ,σ,s,S,hσ,hΛ,hS,_,hQ⟩ :=
    exists_integral_slices_of_convergent_zoom hI hT hWin a hCover hChart ha p hp hInv F hFM
      hTrack hF hSmooth hFrame hFlow μ hμ hD hInitial hG y scales hpos hzero hν
  let := hi.1
  obtain ⟨_,_,hs,hphys,hv,_,hl,hh,_⟩ := hS
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hd,_⟩ := hg
  refine ⟨σ,s,S,Λ,θ,hσ,hs,hΛ,support_curvature_subset_of_localHausdorff
    S hl Measure.isClosed_support hh, hw.upperSemicontinuous_density (fun x ↦ (hd x).2.2),
    ?_,fun j ↦ ⟨(hphys j).2.1,(hphys j).2.2.1,(hphys j).2.2.2.1⟩,?_,hl,hh,?_⟩
  · intro x hx
    have hx' : x ∈ (surfaceVarifoldMass W).support := by rw [hm]; exact hx
    obtain ⟨⟨m,hp,he⟩,hd',_⟩ := ht x hx'
    rw [he,hm] at hd'
    exact ⟨m,hp,he,hd'⟩
  · simp_rw [← ProperImmersedSurfaceSlice.surfaceVarifoldMass_eq,← hm]
    exact hv.surfaceVarifoldMass
  · intro ε hε
    obtain ⟨Q,hq',_⟩ := hQ ε hε
    have hnum := fun (r : ℝ) (hr : 0 < r) ↦ hq'.ncard_ball hC hε hr
    obtain ⟨_,_,hq,hc,hd,_,hsmall⟩ := hq'
    refine ⟨Q,hc,hd,hq,hnum,?_⟩
    intro x hx R hR
    obtain ⟨r,hr,hr',b,hb,hg,hu⟩ := hsmall R ((norm_nonneg x).trans_lt hR) {x}
      isCompact_singleton (singleton_subset_iff.mpr ⟨by simpa using hR,hx.2⟩)
    exact ⟨r,hr,hr',(hg x rfl).1,(hg x rfl).2.trans hb,hu.mono fun _ h ↦ (h x rfl).trans hb⟩

-- At unit density both support inclusions and the marked tests use the
-- same plane at a given scale. No single direction is assumed.
example {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {θ : E → ℝ} (hW : IsWeakStaticSurfaceShrinker W) (ht : HasIntegralPlaneTangents W θ)
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) (h1 : θ x = 1)
    (K : Set E) (hK : IsCompact K) (T : Finset (SurfaceVarifoldPoint E → ℝ))
    (hT : ∀ f ∈ T, Continuous f ∧ HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ P : SurfacePlane E,
      let A := {z | x + r • z ∈ (surfaceVarifoldMass W).support}
      let B := {z | P.val z = z}
      K ∩ A ⊆ Metric.thickening ε B ∧ K ∩ B ⊆ Metric.thickening ε A ∧
        ∀ f ∈ T, |(∫ q, f q ∂parabolicSurfaceVarifoldRescale x r W) -
          ∫ q, f q ∂P.markedArea| < ε := by
  have hmin : ∀ᶠ y in 𝓝 x, y ∈ (surfaceVarifoldMass W).support → θ x ≤ θ y := by
    filter_upwards with u hu
    obtain ⟨n,hn,he⟩ := (ht u hu).1
    rw [h1,he]
    exact_mod_cast hn
  simpa only [h1,ENNReal.ofReal_one,one_smul] using
    hW.eventually_flat_of_local_min ht hx hmin K hK T hT hε

end LeanGeometry.Ilmanen1995
