module

public import LeanGeometry.Ilmanen1995.UniformAnnularMass
public import LeanGeometry.Ilmanen1995.PrescribedDichotomy
public import LeanGeometry.Ilmanen1995.DiskInjectivity
public import LeanGeometry.Ilmanen1995.DiskProperEmbedding
public import LeanGeometry.Ilmanen1995.PrescribedProper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Embedded disks and properly immersed annuli at the prescribed radius

Ilmanen (1995), Lemma 12, pp. 26–27. The disk has a positive minimum
distance from the center. On the annulus all levels are regular and
the same positive winding index controls the mass. This statement does
not identify the index with the order in a conformal filling chart.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- A connected component over a punctured half-ball. Properness refers to
the punctured target. Each disk is smoothly embedded in the ambient space,
and the annular winding controls the area counted on the material. -/
@[expose] public def EmbeddedShrinkerChartAtlas.HasHalfBallComponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : EmbeddedShrinkerChartAtlas E)
    (q : E) (r L C ε : ℝ) (U : Opens A.manifold) : Prop :=
  ∃ g : U → ↥(ball q (r / 2) \ {q}), (∀ z, (g z : E) = A.immersion z.val) ∧
    IsProperMap g ∧ ContMDiff IP 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
    (∀ z, Injective (mfderiv IP 𝓘(ℝ, E) (Subtype.val ∘ g) z)) ∧
    ((IsClosedEmbedding g ∧
      Manifold.IsSmoothEmbedding IP 𝓘(ℝ, E) ∞ (fun x : U ↦ A.immersion x.val) ∧
      ∃ z : U, 0 < ‖A.immersion z.val - q‖ ∧
        (∀ w : U, w ≠ z → ‖A.immersion z.val - q‖ < ‖A.immersion w.val - q‖) ∧
        ∃ e : U ≃ₜ ↥(ball (0 : ℂ) 1), (e z : ℂ) = 0) ∨
    (Nonempty (U ≃ₜ ↥(ball (0 : ℂ) 1 \ {0})) ∧
      (∀ z ∈ U, letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
        mfderiv IC IR (atlasRadialSq A q) z ≠ 0) ∧
      A.HasAnnularIndexEstimate q r L C ε U))

/-- No prior choice of a regular component or a smaller radius is needed.
The alternatives apply to every component of the material preimage. -/
public theorem exists_uniform_half_ball (D : ℝ) :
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
      ∀ x ∈ H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}),
        ∀ U : Opens H.atlas.manifold, (U : Set H.atlas.manifold) =
          connectedComponentIn (H.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x →
        H.atlas.HasHalfBallComponent q r (sliceLengthFactor D) C₁ ε U := by
  obtain ⟨C₁,hC₁,e,he,harea⟩ := exists_uniform_annular_index_and_mass D
  obtain ⟨K,hK,w,hw,hcurv⟩ := exists_prescribed_atlas_curvature_threshold D
  refine ⟨C₁,hC₁,min e (min w ((1/2000000)/K)), lt_min he (lt_min hw (by positivity)),?_⟩
  intro E _ _ _ _ _ M _ _ _ _ _ _ _ _ μ ν y T d W A θ τ P F ρ k t S Λ hΛ C B Q q ε₀ ε R r H
    h hsel hd hQ hε hε₄ hR hr hb hm x hx U hU
  obtain ⟨he',hw'⟩ := le_min_iff.mp hε₄
  obtain ⟨hw'',hK'⟩ := le_min_iff.mp hw'
  have hη : K * ε ≤ 1/2000000 := by linarith only [(le_div_iff₀ hK).mp hK']
  have hloc := hcurv h hsel hd H ⟨hε.1,hw''⟩ (R := R)
  obtain ⟨haway, hdecay⟩ := H.prescribed_half_ball_bound hQ hε hR hr hb hm hloc
  obtain ⟨g, hg, hp, hs, hi⟩ := H.component_proper_immersion haway hx U hU
  refine ⟨g, hg, hp, hs, hi, ?_⟩
  rcases H.prescribed_disk_or_regular_annulus hQ hε hR hr hb hm
      (show K * ε < 1/2 by linarith only [hη]) hloc x hx U hU with
      ⟨z,hmin,hreg,heq⟩ | ⟨hreg,ht⟩
  · have hsub := hU.le.trans (connectedComponentIn_subset _ x)
    have hz : 0 < ‖H.atlas.immersion z.val - q‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hsub z.property).2)
    have hconn : IsConnected (U : Set H.atlas.manifold) := by
      rw [hU]
      exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
    have hinj : InjOn H.atlas.immersion U := by
      apply H.atlas.injOn_of_disk_minimum (R := r/2) q U z.val z.property hz
        (fun y hy hne ↦ hmin ⟨y, hy⟩ (fun he ↦ hne (congrArg Subtype.val he)))
        U.isOpen hconn _ _ hreg
      · intro y hy
        exact (hdecay y (hsub hy)).trans (by linarith only [hη])
      · intro y hy
        rw [← dist_eq_norm]
        exact (hsub hy).1
      · intro c d hc hd
        have hcompact := (H.isCompact_component_radial_band haway hx U hU c d hc hd).image
          continuous_subtype_val
        convert hcompact using 1
        ext y
        simp [and_comm]
    obtain ⟨hemb, hsmooth⟩ := H.atlas.isSmoothEmbedding_of_proper_injOn U g hg hp hinj
    exact Or.inl ⟨hemb, hsmooth, z, hz, hmin, heq⟩
  · rw [← hU] at hreg
    exact Or.inr ⟨ht,hreg,harea H h hsel hd hQ hε he' hR hr hb hm x hx U hU hreg⟩

end LeanGeometry.Ilmanen1995
