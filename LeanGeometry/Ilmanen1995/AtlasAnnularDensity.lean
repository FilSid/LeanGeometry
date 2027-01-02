module

public import LeanGeometry.Ilmanen1995.AnnularDensitySum
import LeanGeometry.Ilmanen1995.UniformBranchDensity
import LeanGeometry.Ilmanen1995.UniformHalfBall
import LeanGeometry.Ilmanen1995.AnnularEndDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The density sum at a concentration point

Ilmanen (1995), Step 4 and Lemma 12. The actual ends over a sufficiently
small punctured ball cannot be disks: each radial parametrization reaches
arbitrarily small radii. On these same material ends the winding limits
therefore exist and sum to the ambient density.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

private theorem radial_annulus_not_minimal {X E : Type*} [NormedAddCommGroup E]
    {f : X → E} {ψ : 𝔻* → X} {q : E} {r : ℝ} (hr : 0 < r)
    (h : ∀ z, ‖f (ψ z) - q‖ = r * ‖(z : ℂ)‖)
    (x : X) (hx : x ∈ range ψ) : ∃ y ∈ range ψ, ‖f y - q‖ < ‖f x - q‖ := by
  obtain ⟨z,rfl⟩ := hx
  have hz : 0 < ‖(z:ℂ)‖ := norm_pos_iff.mpr z.2.2
  have hz' : ‖(z:ℂ)‖ < 1 := by simpa using z.2.1
  let w : 𝔻* := ⟨(z:ℂ)/2,by
    refine ⟨?_,div_ne_zero (show (z:ℂ) ≠ 0 from z.2.2) (by norm_num)⟩
    rw [mem_ball,dist_zero_right,norm_div]
    norm_num
    linarith⟩
  refine ⟨ψ w,mem_range_self _,?_⟩
  rw [h,h]
  apply mul_lt_mul_of_pos_left _ hr
  change ‖(z:ℂ)/2‖ < _
  rw [norm_div]
  norm_num
  exact z.2.2

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {m : ℝ → Measure E} {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d C : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

/-- The total density is the sum of the positive winding indices of
the very same annuli used for the material mass decomposition. -/
public theorem UnconditionalShrinkerAtlasData.exists_annular_ends_with_density
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B) (q : E) (hq : q ∈ Q) :
    ∃ δ > 0, ball q δ ∩ Q ⊆ {q} ∧ ∀ r ∈ Ioc 0 δ,
      HasAnnularDensityAt (ν (-1)) D.atlas.immersion q r := by
  obtain ⟨δ,hδ,hiso,hends⟩ := D.exists_annular_ends_with_mass h hsel hQ q hq
  obtain ⟨C₁,_,v,hv,hidx⟩ := exists_uniform_annular_density_index d
  obtain ⟨_,_,u,hu,hhalf⟩ := exists_uniform_half_ball d
  obtain ⟨w,hw,hwe,_⟩ :=
    hQ.2.2.2.2.2.2 1 zero_lt_one ∅ isCompact_empty (empty_subset _)
  have he : 0 < ε := hw.trans_le (by simpa using hwe)
  let e := min ε (min u v)
  have hep : 0 < e := lt_min he (lt_min hu hv)
  have he' : e ∈ Ioc 0 ε := ⟨hep,min_le_left _ _⟩
  let R := ‖q‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hmass := (tendsto_measure_puncturedBall_zero Λ q).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hep)))
  obtain ⟨a,ha,ha₀,ha'⟩ :=
    (hmass.and (Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hep hR)))).exists
  refine ⟨min δ (a/2),lt_min hδ (half_pos ha₀),
    (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))).trans hiso,?_⟩
  intro r hr
  obtain ⟨hrδ,hra⟩ := le_min_iff.mp hr.2
  have hr' : 2*r ≤ a := by linarith only [hra]
  have hs : 2*r ∈ Ioc 0 (e/R) := ⟨mul_pos two_pos hr.1,hr'.trans (lt_min_iff.mp ha').2.le⟩
  have hb : ball q (2*r) ⊆ ball 0 R := by
    intro z hz
    rw [mem_ball]
    unfold R
    linarith only [dist_triangle z q 0,dist_zero_right q,mem_ball.mp hz,hr',(lt_min_iff.mp ha').1]
  have hm : Λ (ball q (2*r) \ {q}) < ENNReal.ofReal (e^2) :=
    (measure_mono (sdiff_subset_sdiff_left (ball_subset_ball hr'))).trans_lt ha
  have ha₁ := hidx D h hsel le_rfl hQ he'
    ((min_le_right ε (min u v)).trans (min_le_right _ _)) hR hs hb hm
  have ha₂ := hhalf D h hsel le_rfl hQ he'
    ((min_le_right ε (min u v)).trans (min_le_left _ _)) hR hs hb hm
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ha₁ ha₂
  obtain ⟨n,ψ,hn,hψ,hrad,hp,hcov,hK,hmeas,heq⟩ := hends r ⟨hr.1,hrδ⟩
  refine ⟨n,ψ,hn,hψ,hrad,hp,hcov,hK,hmeas,heq,?_⟩
  let U (i : Fin n) : Opens D.atlas.manifold := ⟨range (ψ i),(hψ i).isOpen_range⟩
  have hi (i : Fin n) : ∃ κ : ℕ, 0 < κ ∧ D.atlas.regionMass (U i) ≠ ⊤ ∧
      Tendsto (D.atlas.regionDensityRatio (U i) q) (𝓝[>] 0) (𝓝 (κ:ℝ)) := by
    obtain ⟨x,hx,hU⟩ := radial_annulus_component hψ hp hcov i
    obtain ⟨_,_,_,_,_,hdisk | hann⟩ := ha₂ x hx (U i) hU
    · obtain ⟨_,_,z,_,hmin,_⟩ := hdisk
      obtain ⟨y,hy,hy'⟩ := radial_annulus_not_minimal hr.1 (hrad i) z.val z.property
      have hyz : (⟨y,hy⟩ : U i) ≠ z := by
        intro he
        have hy'': y = z.val := congrArg Subtype.val he
        exact hy'.ne (congrArg (fun t ↦ ‖D.atlas.immersion t - q‖) hy'')
      exact (hy'.not_ge (hmin ⟨y,hy⟩ hyz).le).elim
    · obtain ⟨κ,hκ,_,hf,_,hl,_⟩ := ha₁ x hx (U i) hU hann.2.1
      exact ⟨κ,hκ,hf,hl⟩
  choose κ hκ hf hl using hi
  have hc (i : Fin n) : D.atlas.regionMeasure (U i) = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card ↥((D.atlas.immersion ∘ ψ i) ⁻¹' {z}) : ℝ≥0∞)) :=
    D.atlas.regionMeasure_range (hψ i).injective
  refine ⟨κ,hκ,fun i ↦ ?_,D.atlas.tendsto_sum_region_density hr.1 ?_
    (fun i ↦ U i) κ ?_ hf hl⟩
  · rw [← hc]
    exact hl i
  · rw [D.mass_eq_withDensity_card_fiber h hQ.2.2.2.2.1]
    simpa only [EmbeddedShrinkerChartAtlas.regionMeasure,univ_inter] using
      D.atlas.regionMeasure_singleton univ q
  · exact heq.trans (Finset.sum_congr rfl fun i _ ↦ (hc i).symm)

end LeanGeometry.Ilmanen1995
