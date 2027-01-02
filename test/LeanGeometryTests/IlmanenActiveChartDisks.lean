module

import LeanGeometry.Ilmanen1995.ActiveChartDisks
import LeanGeometry.Ilmanen1995.ControlledAtlasLifts
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! # Controlled atlas disks, the lift domain and the lifted annulus diameter -/

namespace LeanGeometryTests.IlmanenActiveChartDisks

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.CollaredRegion
open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Classical ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

-- Apply the chart and velocity estimates on the lift domain of a single
-- slice. The exterior and every full collar stay in that domain, so all
-- points of a lifted annulus are close by the velocity estimate.
private theorem disks_and_diameter {Y M E : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace Plane Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Y → E} (hG : Continuous G) (X : M → E) (Φ : Y → M)
    {R H η μ ρ : ℝ} {K K₀ : Set E} {W : Set Y}
    (hH : 1 ≤ H) (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2))
    (hvel : ∀ γ : ℝ → Y, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ W →
      DifferentiableAt ℝ (X ∘ Φ ∘ γ) t ∧
        ‖deriv (X ∘ Φ ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖)
    {m : ℕ} (e : Fin m → OpenPartialHomeomorph Y E2) (c : Fin m → E2) (r : Fin m → ℝ)
    (he : ∀ i, ContMDiffOn IP I2 ∞ (e i) (e i).source)
    (he' : ∀ i, ContMDiffOn I2 IP ∞ (e i).symm (e i).target)
    (hr : ∀ i, 0 < r i ∧ r i < R) (hsum : (∑ i, r i) < η)
    (hpair : Pairwise (Disjoint on fun i ↦ (e i).symm '' closedBall (c i) (r i)))
    (hmiss : G ⁻¹' K \ (⋃ i, (e i).symm '' closedBall (c i) (r i)) ⊆ W)
    (hctrl : ∀ i, closedBall (c i) R ⊆ (e i).target ∧
      (∀ z ∈ closedBall (c i) R, ∀ w ∈ closedBall (c i) R,
        dist (G ((e i).symm z)) (G ((e i).symm w)) ≤ H * dist z w) ∧
      ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall (c i) R →
        ContMDiffAt IR IP ∞ ((e i).symm ∘ γ) t ∧
        ‖deriv (G ∘ (e i).symm ∘ γ) t‖ ≤ H * ‖deriv γ t‖)
    (V : Opens Y) (hV : (V : Set Y) ⊆ G ⁻¹' K₀) (hpad : thickening μ K₀ ⊆ interior K)
    (hμη : 4 * H * η < μ) :
    let D := fun i ↦ (e i).symm '' closedBall (c i) (r i)
    let I := {i : Fin m // (D i ∩ (V : Set Y)).Nonempty}
    ∃ (b : I → ℝ) (T : I → Opens Y) (k : ∀ i, Diffeomorph IP IP (T i) modelDisk ∞)
        (a : I → OpenPartialHomeomorph Y ℂ),
      let P := V ⊔ ⨆ i, T i
      (∑ i, b i) < 2 * η ∧ (∀ i : I, r i.val < η) ∧ Pairwise (Disjoint on fun i ↦ (T i : Set Y)) ∧
      (∀ i, ((T i : Set Y) ∩ V).Nonempty) ∧ (∀ i, (T i : Set Y) ⊆ G ⁻¹' interior K) ∧
      (∀ i, (a i).source = T i) ∧ (∀ i, (a i).target = ball 0 (9 / 4)) ∧
      (∀ i (x : T i), a i x.val = Complex.equivRealProdCLM.symm (k i x).val) ∧
      (∀ i, T i ≤ P) ∧ (P : Set Y) ⊆ G ⁻¹' interior K ∧
      (P : Set Y) \ (⋃ i, (a i).symm '' closedBall 0 2) ⊆ W ∧
      (∀ i, (a i).symm '' collarAnnulus ⊆ W) ∧
      (∀ i, (T i : Set Y) \ D i.val ⊆ W) ∧
      ∀ i, ∀ z ∈ collarAnnulus, ∀ w ∈ collarAnnulus,
        dist (X (Φ ((a i).symm z))) (X (Φ ((a i).symm w))) ≤ 40 * H * r i.val := by
  intro D I
  obtain ⟨b, T, k, a, hb, _, hbs, hT, _, hmeet, hTK, hTe, has, hat, ha, _, _, _, _, hann,
    _, hTW, hcoordW, hannW, hPK, hBW⟩ :=
    exists_active_chart_disks hG e c r he he' hr hsum hpair hmiss
      (fun i ↦ (hctrl i).1) (fun i ↦ (hctrl i).2.1) hH hV hpad hμη
  refine ⟨b, T, k, a, ?_⟩
  intro P
  have hp : (P : Set Y) = (V : Set Y) ∪ ⋃ i, (T i : Set Y) := by
    unfold P
    rw [Opens.coe_sup, Opens.coe_iSup]
  have hrη (i : I) : r i.val < η :=
    (Finset.single_le_sum (fun j _ ↦ (hr j).1.le) (Finset.mem_univ i.val)).trans_lt hsum
  refine ⟨hbs, hrη, hT, hmeet, hTK, has, hat, ha, fun i ↦ le_sup_of_le_right (le_iSup T i),
    hp.subset.trans hPK, by rwa [hp], hannW, hTW, ?_⟩
  intro i z hz w hw
  have hz' := hann i hz
  have hw' := hann i hw
  rw [hTe] at hz' hw'
  refine (dist_le_of_controlled_atlas_lift (X := X ∘ Φ) hρ hH (hr i.val).1
    ((hb i).2.trans_le (min_le_left _ _)) hvel (e i.val).symm (hctrl i.val).2.2
    (hcoordW i) hz' hw').trans ?_
  linarith [mul_le_mul_of_nonneg_left ((hb i).2.le.trans (min_le_right _ _))
    (zero_le_one.trans hH)]

-- Use the actual common diagonal. The region V is chosen after the
-- slice index, while H is fixed before the radius budget.
example {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K K₀ : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {ρ δ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hpad : thickening δ K₀ ⊆ interior K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ ζ η : ℝ, 0 < ζ → 0 < η → 4 * H * η < δ → ∀ᶠ j in atTop,
      let G := D.atlas.immersion
      let X := (S (D.diag j)).position
      ∃ (Z : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
        IsLocalDiffeomorphOn IP IP ∞ Φ Z ∧ InjOn Φ Z ∧
        (∀ y ∈ Z, dist (X (Φ y)) (G y) < ζ) ∧
        ∀ V : Opens D.atlas.manifold, (V : Set D.atlas.manifold) ⊆ G ⁻¹' K₀ →
          ∃ (I : Type) (U : I → Opens D.atlas.manifold)
            (a : I → OpenPartialHomeomorph D.atlas.manifold ℂ),
            let P := V ⊔ ⨆ i, U i
            Finite I ∧ Pairwise (Disjoint on fun i ↦ (U i : Set D.atlas.manifold)) ∧
            (∀ i, ((U i : Set D.atlas.manifold) ∩ V).Nonempty) ∧
            (P : Set D.atlas.manifold) ⊆ G ⁻¹' interior K ∧
            (P : Set D.atlas.manifold) \ (⋃ i, (a i).symm '' closedBall 0 2) ⊆ Z ∧
            (∀ i, (a i).symm '' collarAnnulus ⊆ Z) ∧
            ∀ i, ∀ z ∈ collarAnnulus, ∀ w ∈ collarAnnulus,
              dist (X (Φ ((a i).symm z))) (X (Φ ((a i).symm w))) < 40 * H * η := by
  obtain ⟨_, _, _, _, H, _, _, _, _, hH, hev⟩ := D.exists_controlled_atlas_lifts
    hsel hQ hε hK hKQ hρ
  refine ⟨H, hH, fun ζ η hζ hη hδ ↦ ?_⟩
  filter_upwards [hev hζ hη] with j hj
  intro G X
  obtain ⟨Z, Φ, _, hloc, hinj, hdist, _, hvel, m, e, c, r, he, he', hr, hsum,
    hpair, hmiss, hctrl⟩ := hj
  refine ⟨Z, Φ, hloc, hinj, hdist, fun V hV ↦ ?_⟩
  obtain ⟨_, U, _, a, _, hrη, hU, hmeet, _, _, _, _, _, hp, hB, hann, _, hd⟩ :=
    disks_and_diameter D.atlas.contMDiff_immersion.continuous X Φ hH hρ hvel e c r he he' hr
      hsum hpair hmiss hctrl V hV hpad hδ
  refine ⟨_, U, a, ?_⟩
  intro P
  exact ⟨inferInstance, hU, hmeet, hp, hB, hann, fun i z hz w hw ↦
    (hd i z hz w hw).trans_lt (mul_lt_mul_of_pos_left (hrη i) (by linarith))⟩

assert_no_sorry UnconditionalShrinkerAtlasData.exists_controlled_subsurface_lifts
assert_no_sorry UnconditionalShrinkerAtlasData.exists_controlled_atlas_lifts
assert_no_sorry dist_le_of_controlled_atlas_lift
assert_no_sorry exists_active_chart_disks

end LeanGeometryTests.IlmanenActiveChartDisks
