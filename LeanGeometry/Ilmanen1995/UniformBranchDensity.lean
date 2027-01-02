module

public import LeanGeometry.Ilmanen1995.AnnularDensity
import LeanGeometry.Ilmanen1995.NestedAnnularComponent
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Density and winding on regular annular components

Ilmanen (1995), Lemma 12. The same branch has a positive integral
area density, equal to the winding on every spherical cut. All
constants are fixed before the choice of flow and ambient space.
-/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem exists_density_threshold (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ e > (0 : ℝ), ∀ ε ∈ Ioc 0 e, 4 * C * ε^2 < η := by
  have hc : Continuous (fun t : ℝ ↦ 4 * C * t^2) := by fun_prop
  have h : ∀ᶠ t in 𝓝 (0:ℝ), 4 * C * t^2 < η :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨u,hu,he⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨u/2,half_pos hu,fun ε hε ↦ he (y := ε) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hε.1]; linarith [hε.2])⟩

private theorem tendsto_punctured_double_ball {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {Λ : Measure E} {q : E} {r : ℝ}
    (hr : 0 < r) (hm : Λ (ball q r \ {q}) ≠ ⊤) :
    Tendsto (fun s : ℝ ↦ Λ (ball q (2*s) \ {q})) (𝓝[>] 0) (𝓝 0) := by
  have hb (s : ℝ) : MeasurableSet (ball q s \ {q}) :=
    measurableSet_ball.diff (measurableSet_singleton _)
  rw [← measure_empty (μ := Λ)]
  refine tendsto_measure_of_ae_tendsto_indicator _ MeasurableSet.empty
    (fun s ↦ hb (2*s)) (hb r) hm ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (half_pos hr)] with s hs
    exact fun _ h ↦ ⟨ball_subset_ball (by linarith [hs.2]) h.1,h.2⟩
  · refine Eventually.of_forall fun z ↦ ?_
    by_cases hz : z = q
    · subst z
      exact Eventually.of_forall fun _ ↦ by simp
    filter_upwards [Ioc_mem_nhdsGT (half_pos (dist_pos.mpr hz))] with s hs
    exact iff_of_false (fun h ↦ (mem_ball.mp h.1).not_ge (by linarith [hs.2])) (notMem_empty _)

/-- Uniform mass and winding estimates together with the geometric
density limit for the same material component. -/
public theorem exists_uniform_annular_density_index (D : ℝ) :
    ∃ C₁ > (0 : ℝ), ∃ ε₄ > (0 : ℝ),
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
      [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
      [SecondCountableTopology M] [IsManifold IP ∞ M] [Nonempty M]
      {μ ν : ℝ → Measure E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
      {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
      {F : ℝ × M → E} {ρ : ℝ → Measure M} {k t : ℕ → ℝ}
      {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} [Λ.Regular] {C : ℝ} {B : ℝ → ℝ}
      {Q : Set E} {q : E} {ε₀ ε R r : ℝ} (H : UnconditionalShrinkerAtlasData M E S W ν θ Q),
      HasIntegralGaussianBlowup μ y T ν W A θ τ P d →
      HasGaussianBlowupSelection F ρ y T k t S W (ν (-1)) Λ C B → d ≤ D →
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε₀ B →
      ε ∈ Ioc 0 ε₀ → ε ≤ ε₄ → 0 < R → r ∈ Ioc 0 (ε / R) →
      ball q r ⊆ ball 0 R → Λ (ball q r \ {q}) < ENNReal.ofReal (ε ^ 2) →
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}), ∀ U : Opens H.atlas.manifold,
        (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        (∀ z ∈ U, letI : ChartedSpace ℂ H.atlas.manifold := atlasChartedSpaceComplex H.atlas
          mfderiv IC IR (atlasRadialSq H.atlas q) z ≠ 0) →
        H.atlas.HasAnnularDensityIndex q r (sliceLengthFactor D) C₁ ε U := by
  obtain ⟨C₁,hC,e,he,hu⟩ := exists_uniform_annular_index_and_mass D
  obtain ⟨v,hv,hgap⟩ := exists_density_threshold C₁ (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨C₁,hC,min e v,lt_min he hv,?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm x hx U hU hreg
  have haway : ball q (r / 2) \ {q} ⊆ Qᶜ := by
    intro z hz hzQ
    rw [hQ.1] at hzQ
    have hz' : z ∈ ball q r \ {q} := ⟨ball_subset_ball (half_le_self hr.1.le) hz.1,hz.2⟩
    exact hm.not_ge ((ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.1.le hε.2 2)).trans
      (le_trans hzQ (measure_mono (singleton_subset_iff.mpr hz'))))
  have hεe := (le_min_iff.mp hε₄).1
  have hh := hu H h hsel hd hQ hε hεe hR hr hb hm x hx U hU hreg
  have hi (s : ℝ) (hs : s ∈ Ioc 0 (r/2)) (ε' : ℝ) (hε' : ε' ∈ Ioc 0 ε)
      (hsmall : 2*s ≤ ε'/R) (hm' : Λ (ball q (2*s) \ {q}) < ENNReal.ofReal (ε'^2)) :
      H.atlas.HasAnnularIndexEstimate q (2*s) (sliceLengthFactor D) C₁ ε'
        ((U : Set H.atlas.manifold) ∩ H.atlas.immersion ⁻¹' ball q s) := by
    have hs' : 2*s ∈ Ioc 0 r := ⟨mul_pos two_pos hs.1,by linarith [hs.2]⟩
    obtain ⟨z,hz,hV,hreg'⟩ :=
      H.nested_regular_component haway hx U hU (fun w hw ↦ hreg w (hU.ge hw)) (2*s) hs'
    let V : Opens H.atlas.manifold :=
      ⟨(U : Set H.atlas.manifold) ∩ H.atlas.immersion ⁻¹' ball q (2*s/2),
        U.isOpen.inter (isOpen_ball.preimage H.atlas.contMDiff_immersion.continuous)⟩
    have hh' := hu H h hsel hd hQ ⟨hε'.1,hε'.2.trans hε.2⟩ (hε'.2.trans hεe)
      hR ⟨hs'.1,hsmall⟩ ((ball_subset_ball hs'.2).trans hb) hm' z hz V hV.symm hreg'
    simpa only [V,Opens.coe_mk,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hh'
  refine H.atlas.annular_density_of_nested hr.1 hC (hgap ε ⟨hε.1,(le_min_iff.mp hε₄).2⟩)
    (fun _ hz ↦ (connectedComponentIn_subset _ x (hU.le hz)).1) hh ?_ ?_
  · intro s hs
    have hs' : 2*s ≤ r := by linarith [hs.2]
    exact hi s hs ε ⟨hε.1,le_rfl⟩ (hs'.trans hr.2)
      ((measure_mono (show ball q (2*s) \ {q} ⊆ ball q r \ {q} from
        fun _ hz ↦ ⟨ball_subset_ball hs' hz.1,hz.2⟩)).trans_lt hm)
  · intro η hη
    obtain ⟨u,hupos,hsmall⟩ := exists_density_threshold C₁ hη
    let ε' := min ε u
    have hpos : 0 < ε' := lt_min hε.1 hupos
    have hlim := tendsto_punctured_double_ball hr.1 (hm.trans_le le_top).ne
    have hv' : 0 < ENNReal.ofReal (ε'^2) := ENNReal.ofReal_pos.mpr (by positivity)
    filter_upwards [Ioc_mem_nhdsGT (half_pos hr.1),
      Ioc_mem_nhdsGT (half_pos (div_pos hpos hR)),hlim.eventually (gt_mem_nhds hv')]
      with s hs hs' hms
    exact ⟨ε',hsmall ε' ⟨hpos,min_le_right _ _⟩,hi s hs ε' ⟨hpos,min_le_left _ _⟩
      (by linarith [hs'.2]) hms⟩

end LeanGeometry.Ilmanen1995
