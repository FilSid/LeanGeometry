module

public import LeanGeometry.Ilmanen1995.PrescribedProjectionSequence
import Mathlib.Tactic.Linarith

/-! # End comparison with prescribed material exceptions

Ilmanen (1995), pp. 24–25. Use the same radii for the assigned material
sets, the annular decomposition, the projected comparison, and the
passage from positive holes to punctures.
-/

namespace LeanGeometry.Ilmanen1995

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

section

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : EmbeddedShrinkerChartAtlas E} {K : Set A.manifold}
    {S : A.ProjectionStarCover K} {X : M → E} {C O : Set E}
    {κ ρ ξ : ℝ} {J γ : Type} {W : J → Set A.manifold} {L : J → Set M}
    {B : γ → Set M}

/-- Increase the bound on the second homotopy alone. -/
public theorem HasPrescribedProjectedCut.mono_adjustment
    (h : HasPrescribedProjectedCut S X C O κ ξ W L B) (hle : κ ≤ ρ) :
    HasPrescribedProjectedCut S X C O ρ ξ W L B := by
  obtain ⟨ho, hs, V, U, g, hB, hV, hp, F, e, he, hfix, hd,
    ⟨H, hc, h0, h1, hout, hin, hd'⟩, hrest⟩ := h
  exact ⟨ho, hs, V, U, g, hB, hV, hp, F, e, he, hfix, hd,
    ⟨H, hc, h0, h1, hout, hin, fun s t x ↦ (hd' s t x).trans_le hle⟩, hrest⟩

end

namespace UnconditionalShrinkerAtlasData

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open ProperImmersedSurfaceSlice
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    {m : ℝ → Measure E} {A : Set E} {τ : A → SurfacePlane E}
    {P : ℝ → E → SurfacePlane E} {d : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    {M' N : Type*} [TopologicalSpace M'] [ChartedSpace Plane M'] [LindelofSpace M']
    [IsManifold IP ∞ M'] [TopologicalSpace N] [ChartedSpace Plane N] [LindelofSpace N]
    [IsManifold IP ∞ N] {X : ℕ → M' → E} {f : N → E}

/-- Compare the same cuts both before and after stretching the holes.
The labels are actual component sets in the original material. -/
public theorem exists_prescribed_projected_cuts_below
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hd : d ≤ L) (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    (hnested : ∀ p ∈ (ν (-1)).support \ Q, ∃ n : ℕ,
      0 < n ∧ θ p = n ∧ HasNestedMaterialCuts (S ∘ D.diag) p n)
    (u : Diffeomorph IP IP M M' ∞) (hu : ∀ j, (S (D.diag j)).position = X j ∘ u)
    (hX : ∀ j, ContMDiff IP 𝓘(ℝ, E) ∞ (X j)) (hproper : ∀ j, IsProperMap (X j))
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hbridge : ∀ U : Set E, IsOpen U → U ⊆ Qᶜ →
      OpenPartsDiffeomorphic (D.atlas.immersion ⁻¹' U) (f ⁻¹' U))
    (bound : E → ℝ) (hbound : ∀ q ∈ Q, 0 < bound q)
    {γ : ℕ → Type} [∀ j, Fintype (γ j)] (E₀ : ∀ j, γ j → Set M')
    (hE : ∀ᶠ j in atTop, ∀ i, IsPreconnected (E₀ j i) ∧ Bornology.IsBounded (X j '' E₀ j i))
    (hdiam : Tendsto (fun j ↦ ∑ i, Metric.diam (X j '' E₀ j i)) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧
      IsExcisedMaterialSequence Q cap (X ∘ j) f R r K ∧
      (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
        r n q < bound q) ∧
      (∀ n,
        let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
        let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        ∃ (K₃ : Set D.atlas.manifold) (S₀ : D.atlas.ProjectionStarCover K₃)
            (l : ℕ) (W₀ : Fin l → Set D.atlas.manifold) (lab : Fin l → D.atlas.ι) (ξ : ℝ),
          IsCompact K₃ ∧ (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
          (∀ i, W₀ i ⊆ range (D.atlas.ιMap (lab i))) ∧ ξ ∈ Ioc 0 (1 / R n) ∧
          HasPrescribedProjectedCut S₀ (X (j n)) C O (1 / R n) ξ W₀
            (fun i ↦ u '' D.compSet (lab i) (j n)) (E₀ (j n))) ∧
      ∀ n, let V := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
        OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' V) ∧
        OpenPartsDiffeomorphic (f ⁻¹' V) (f ⁻¹' (ball 0 (R n) \ Q)) := by
  obtain ⟨cap, hcap, hend⟩ := D.exists_end_comparison h hsel hQ
  have hmin : ∀ q ∈ Q, 0 < min (cap q) (bound q) :=
    fun q hq ↦ lt_min (hcap q hq) (hbound q hq)
  obtain ⟨j, hj, R, r, K, hseq, hdif⟩ := D.exists_prescribed_projection_sequence
    h hsel hQ hd hε hnested u hu hX hproper hf hmin E₀ hE hdiam
  refine ⟨j, hj, _, R, r, K, hmin, hseq, ?_, ?_, ?_⟩
  · intro n q hq hactive
    obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
    have hsmall : r n q < 4 * δ := by linarith only [H.width_pos, (hr q hq).2]
    have hqZ : q ∈ Z := by
      by_contra hno
      obtain ⟨x, hx, hx'⟩ := hactive
      exact disjoint_left.mp (H.outside q hq hno)
        (closedBall_subset_closedBall hsmall.le hx) (closedBall_subset_closedBall hR.2.le hx')
    exact hsmall.trans (lt_min_iff.mp (H.below q hqZ)).2
  · intro n
    obtain ⟨K₃, S₀, l, W₀, lab, ξ, hK₃, ho, hc, hl, hξ, hh⟩ := hdif n
    exact ⟨K₃, S₀, l, W₀, lab, ξ, hK₃, ho, hc, hl, hξ, hh.mono_adjustment hξ.2⟩
  intro n U
  obtain ⟨a, b, δ, Z, H, hR, hr, _⟩ := hseq.cuts n
  have H' : ExcisedSliceBuffer Q cap Z a b δ :=
    { H with below := fun z hz ↦ (lt_min_iff.mp (H.below z hz)).1 }
  obtain ⟨V, V', hV, hV', e, _⟩ := hend H' hR hr
  obtain ⟨ho, _, havoid, _⟩ := hseq.ambient_window_exhaustion
  have hmid := hbridge U (ho n) (havoid n)
  have hc : OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary)
      (D.atlas.immersion ⁻¹' U) := by
    rw [hseq.open_part]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hh⟩ := hdif n
    exact (hh.labeled.small le_rfl).projected.openPartsDiffeomorphic (hX (j n)).continuous
  refine ⟨hc.trans hmid, hmid.symm.trans (OpenPartsDiffeomorphic.trans ?_
    (hbridge _ (isOpen_ball.sdiff hQ.2.2.2.1) (fun _ hx ↦ hx.2)))⟩
  unfold U
  rw [← hV, ← hV']
  exact ⟨V.isOpen, V'.isOpen, ⟨e⟩⟩

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
