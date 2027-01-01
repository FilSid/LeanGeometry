module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import all LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import all LeanGeometry.Ilmanen1995.MaterialComponents

/-! # Comparing the marked sheets of two concentric material cuts

If inclusion does not identify components, a single permutation matches
both labelings on the smaller cut. It can be stabilized on a subsequence.
-/

namespace LeanGeometry.Ilmanen1995
open Filter Function MeasureTheory Metric Set Topology
open ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {p : E} {a b r s : ℝ} {m : ℕ}

/-- The two labels agree on the entire small cut after a permutation. -/
public theorem ProperImmersedSurfaceSlice.IsComponentLabeling.exists_matching_perm
    {X : ProperImmersedSurfaceSlice M E} {A B : Fin m → Set M}
    (ha : X.IsComponentLabeling p a r m A) (hb : X.IsComponentLabeling p b s m B)
    (h : X.position ⁻¹' closedBall p s ⊆ X.position ⁻¹' closedBall p r)
    (hi : Bijective (continuous_inclusion h).connectedComponentsMap) :
    ∃ e : Equiv.Perm (Fin m), ∀ j, B j = A (e j) ∩ X.position ⁻¹' closedBall p s := by
  obtain ⟨_, f, hf⟩ := ha
  obtain ⟨_, g, hg⟩ := hb
  let d := Equiv.ofBijective _ hi
  refine ⟨g.trans (d.trans f.symm), fun j ↦ ?_⟩
  rw [hg, hf]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  refine Subset.antisymm (subset_inter (component_mono h _) ?_) ?_
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro x ⟨hx, hxs⟩
    rw [component_mem _ (h hxs)] at hx
    rw [component_mem _ hxs]
    exact hi.1 hx

variable [BorelSpace E] [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {V W : Fin m → Measure (SurfaceVarifoldPoint E)} {η δ : ℝ}

/-- Stabilize the finite permutation along the smaller sequence. The marked
limits may have coincident images, so this comparison uses the actual
material components before taking limits. -/
public theorem HasEmbeddedComponentSequenceId.match_nested
    (ha : HasEmbeddedComponentSequenceId X p a r η V)
    (hb : HasEmbeddedComponentSequence X p b s δ W)
    (hn : ∀ᶠ i in atTop, ∀ t u, (X i).IsCoveringMaterialCut p a t m →
      (X i).IsCoveringMaterialCut p b u m →
        ∃ f : (X i).position ⁻¹' closedBall p u ⊆ (X i).position ⁻¹' closedBall p t,
          Bijective (continuous_inclusion f).connectedComponentsMap) :
    ∃ e : Equiv.Perm (Fin m), ∀ j, (surfaceVarifoldMass (W j)).support ∩ ball p s =
      (surfaceVarifoldMass (V (e j))).support ∩ ball p s := by
  classical
  obtain ⟨hV, t, A, _, hA, _, hlimA⟩ := ha
  obtain ⟨hW, τ, u, B, hτ, hu, hB, _, hlimB⟩ := hb
  have he : ∀ᶠ k in atTop, ∃ e : Equiv.Perm (Fin m), ∀ j,
      B k j = A (τ k) (e j) ∩ (X (τ k)).position ⁻¹' closedBall p (u k) := by
    filter_upwards [hτ.tendsto_atTop.eventually hn] with k hk
    obtain ⟨f, hf⟩ := hk _ _ (hA (τ k)).1 (hB k).1
    exact (hA (τ k)).exists_matching_perm (hB k) f hf
  obtain ⟨e, he'⟩ := frequently_exists.mp he.frequently
  obtain ⟨σ, hσ, hmatch⟩ := exists_strictMono_of_frequently he'
  refine ⟨e, fun j ↦ ?_⟩
  have : (V (e j)).Regular := hV _
  have : (W j).Regular := hW _
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (V (e j))) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  have : IsFiniteMeasureOnCompacts (surfaceVarifoldMass (W j)) :=
    isFiniteMeasureOnCompacts_surfaceVarifoldMass _
  ext x
  simp only [mem_inter_iff]
  refine and_congr_left fun hx ↦ ?_
  obtain ⟨ρ, hxρ, hρ⟩ := exists_between (mem_ball.mp hx)
  have hres : ∀ᶠ k in atTop,
      (surfaceVarifoldMass ((X (τ (σ k))).partVarifold (B (σ k) j))).restrict (ball p ρ) =
      (surfaceVarifoldMass ((X (τ (σ k))).partVarifold (A (τ (σ k)) (e j)))).restrict
        (ball p ρ) := by
    filter_upwards [(hu.comp hσ.tendsto_atTop).eventually (Ioi_mem_nhds hρ)] with k hk
    apply mass_partVarifold_restrict_eq_of_inter_eq _ isOpen_ball.measurableSet
    have hsub : (X (τ (σ k))).position ⁻¹' ball p ρ ⊆
        (X (τ (σ k))).position ⁻¹' closedBall p (u (σ k)) :=
      preimage_mono ((ball_subset_ball (le_of_lt hk)).trans ball_subset_closedBall)
    rw [hmatch k j, inter_assoc, inter_eq_self_of_subset_right hsub]
  exact support_mem_iff_of_eventually_restrict_eq
    ((hlimB j).comp hσ.tendsto_atTop).surfaceVarifoldMass
    ((hlimA (e j)).comp (hτ.comp hσ).tendsto_atTop).surfaceVarifoldMass isOpen_ball hres (mem_ball.mpr hxρ)

end LeanGeometry.Ilmanen1995
