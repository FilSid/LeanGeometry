module

public import LeanGeometry.Ilmanen1995.AtlasMaterialImage
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith

/-! # Comparison on one slice after filling the disks

Ilmanen (1995), Theorem 1(iii), pp. 24–25. The balls used for material
coverage contain the projections of the modified disks in the limit.
For the derivative estimate we instead avoid the balls containing their
material images. These two families have the same diameter bound.
-/

namespace LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData

open Filter Function Set MeasureTheory Metric Topology TopologicalSpace
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W₀ : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W₀ ν θ Q)

/-- Transfer the lift estimates to an open diffeomorphism obtained by filling
the disks. Coverage uses the labels of the original lift only on the exterior.
The comparison map is smooth on the whole filled domain, and its velocity
bound holds along every smooth curve at each point missing the material balls. -/
public theorem filled_material_comparison (k : ℕ)
    {J : Type*} (O : J → Set D.atlas.manifold) (label : J → D.atlas.ι)
    {K K' A : Set E} {ζcov ηcov ζ η ξ ρ : ℝ}
    (hcov : let X := S (D.diag k)
      ∀ (V : Opens D.atlas.manifold) (B : Opens M) (e : Diffeomorph IP IP V B ∞),
        D.atlas.immersion ⁻¹' K' ⊆ V →
        (∀ w : V, dist (X.position (e w).val) (D.atlas.immersion w.val) < ζcov) →
      ∀ {ι : Type} (t : Finset ι) (z : ι → E) (s : ι → ℝ),
        (∀ j ∈ t, 0 ≤ s j) → (∑ j ∈ t, 2 * s j) < ηcov →
        (∀ j, ∀ w : V, w.val ∈ O j → D.atlas.immersion w.val ∈ A →
          D.atlas.immersion w.val ∉ ⋃ v ∈ t, closedBall (z v) (s v) →
          (e w).val ∈ D.compSet (label j) k) →
        X.position ⁻¹' K ⊆ B)
    (hX : ContMDiff IP 𝓘(ℝ, E) ∞ (S (D.diag k)).position)
    (V : Opens D.atlas.manifold) (U : Opens M) (d : Diffeomorph IP IP V U ∞)
    (hV : D.atlas.immersion ⁻¹' K' ⊆ V)
    (W : Set D.atlas.manifold) (Φ : D.atlas.manifold → M)
    (hpos : ∀ y ∈ W, dist ((S (D.diag k)).position (Φ y)) (D.atlas.immersion y) < ξ)
    (hlabel : ∀ i, ∀ y ∈ W ∩ O i, Φ y ∈ D.compSet (label i) k)
    (hvel : let X := S (D.diag k)
      let G := D.atlas.immersion
      ∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ W →
        DifferentiableAt ℝ (X.position ∘ Φ ∘ γ) t ∧
        ‖deriv (X.position ∘ Φ ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖)
    {ι : Type} [Fintype ι] (T : ι → Opens D.atlas.manifold)
    (p z : ι → E) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i < ξ) (hsum : (∑ i, 4 * a i) < min ηcov η)
    (hTsub : ∀ i, ∀ x ∈ T i, dist (D.atlas.immersion x) (p i) < ξ)
    (hsmall : ∀ i, ∀ x ∈ T i, dist (D.atlas.immersion x) (z i) ≤ a i)
    (hoff : ∀ y : V, (∀ i, y.val ∉ T i) → y.val ∈ W ∧ (d y).val = Φ y.val)
    (hdisk : ∀ i, ∀ y : V, y.val ∈ T i →
      (S (D.diag k)).position (d y).val ∈ ball (p i) (2 * a i))
    (hξ : 0 < ξ) (hξ' : 3 * ξ < min ζcov ζ) :
    let X := S (D.diag k)
    let G := D.atlas.immersion
    X.position ⁻¹' K ⊆ U ∧ ∃ F : D.atlas.manifold → E,
      (∀ y : V, F y.val = X.position (d y).val) ∧ ContMDiffOn IP 𝓘(ℝ, E) ∞ F V ∧
      (∀ y ∈ V, dist (F y) (G y) < ζ) ∧ (∀ i, 0 ≤ 2 * a i) ∧
      (∑ i, 2 * (2 * a i)) < η ∧
      ∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
        (∀ i, F (γ t) ∉ closedBall (p i) (2 * a i)) →
        ‖deriv (F ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖ := by
  intro X G
  have hrad (i : ι) : 0 ≤ 2 * a i := mul_nonneg zero_le_two (ha i).1.le
  have hsum' : (∑ i, 2 * (2 * a i)) < min ηcov η := by
    apply lt_of_eq_of_lt _ hsum
    exact Finset.sum_congr rfl (fun i _ ↦ by linarith)
  have hdist (y : V) : dist (X.position (d y).val) (G y.val) < min ζcov ζ := by
    apply lt_trans _ hξ'
    by_cases h : ∃ i, y.val ∈ T i
    · obtain ⟨i, hi⟩ := h
      apply lt_of_le_of_lt (dist_triangle _ (p i) _)
      rw [dist_comm (p i)]
      have hd : dist (X.position (d y).val) (p i) < 2 * a i := hdisk i y hi
      have hg : dist (G y.val) (p i) < ξ := hTsub i _ hi
      linarith [(ha i).2]
    · obtain ⟨hw, he⟩ := hoff y (fun i hi ↦ h ⟨i, hi⟩)
      rw [he]
      exact (hpos _ hw).trans (by linarith)
  constructor
  · refine hcov V U d hV (fun y ↦ (hdist y).trans_le (min_le_left _ _)) Finset.univ z
      (fun i ↦ 2 * a i) (fun i _ ↦ hrad i) (hsum'.trans_le (min_le_left _ _)) ?_
    intro j y hyo _ hnot
    have hout (i : ι) : y.val ∉ T i := by
      intro hi
      apply hnot
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, mem_closedBall.mpr
        ((hsmall i _ hi).trans (by linarith [(ha i).1]))⟩
    obtain ⟨hw, he⟩ := hoff y hout
    rw [he]
    exact hlabel j _ ⟨hw, hyo⟩
  let f : V → E := fun y ↦ X.position (d y).val
  let F := extend Subtype.val f G
  have he (y : V) : F y.val = X.position (d y).val := Subtype.val_injective.extend_apply f G y
  have hF : ContMDiffOn IP 𝓘(ℝ, E) ∞ F V := by
    have hf : ContMDiff IP 𝓘(ℝ, E) ∞ f :=
      hX.comp (contMDiff_subtype_val.comp d.contMDiff)
    have hc : ContMDiff IP 𝓘(ℝ, E) ∞ (fun y : V ↦ F y.val) := by
      rw [show (fun y : V ↦ F y.val) = f from funext he]
      exact hf
    intro x hx
    exact (contMDiffAt_subtype_iff.mp (hc ⟨x, hx⟩)).contMDiffWithinAt
  refine ⟨F, he, hF, ?_, hrad, hsum'.trans_le (min_le_right _ _), ?_⟩
  · intro y hy
    rw [show F y = _ from he ⟨y, hy⟩]
    exact (hdist _).trans_le (min_le_right _ _)
  intro γ t hγ ht havoid
  have hcont : ContinuousAt (F ∘ γ) t :=
    (hF.continuousOn.continuousAt (V.isOpen.mem_nhds ht)).comp hγ.continuousAt
  have hfar (i : ι) : ∀ᶠ u in 𝓝 t, F (γ u) ∉ closedBall (p i) (2 * a i) :=
    hcont.eventually (isClosed_closedBall.isOpen_compl.eventually_mem (havoid i))
  have hlocal : ∀ᶠ u in 𝓝 t, γ u ∈ W ∧ F (γ u) = X.position (Φ (γ u)) := by
    filter_upwards [hγ.continuousAt.eventually (V.isOpen.eventually_mem ht),
      eventually_all.mpr hfar] with u hu hsafe
    let y : V := ⟨γ u, hu⟩
    have hout (i : ι) : y.val ∉ T i := by
      intro hi
      apply hsafe i
      rw [show F (γ u) = _ from he y]
      exact ball_subset_closedBall (hdisk i y hi)
    obtain ⟨hw, heq⟩ := hoff y hout
    exact ⟨hw, (he y).trans (congrArg X.position heq)⟩
  have heq : F ∘ γ =ᶠ[𝓝 t] X.position ∘ Φ ∘ γ := hlocal.mono fun _ h ↦ h.2
  rw [heq.deriv_eq]
  exact (hvel γ t hγ hlocal.self_of_nhds.1).2

end LeanGeometry.Ilmanen1995.UnconditionalShrinkerAtlasData
