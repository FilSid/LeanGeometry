module

public import LeanGeometry.Ilmanen1995.AtlasGenusUnconditionalBound
public import LeanGeometry.Ilmanen1995.AtlasCompactSubsurface
import LeanGeometry.Ilmanen1995.CompactChartSpeed
import LeanGeometry.Ilmanen1995.LiftedAnnulusDiameter
import Mathlib.Tactic.Linarith
import LeanGeometry.Ilmanen1995.GlobalChartSeamBudget
import LeanGeometry.Ilmanen1995.NormalLiftVelocity
import LeanGeometry.Ilmanen1995.GluingLiftedAnnuli

/-! # Normal lifts with a common speed bound and disjoint chart disks

In §4 of Ilmanen (1995), pp. 23–25, the almost graphical part is used
both at the final cut levels and on thin annuli around the discarded
disks. Fix the angular precision first. The chart speed bound, the
available radius and the finite label cover are then independent of
the two final smallness parameters and of the index of the slice.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- A collar in an enlarged chart disk has small material diameter even
when the two boundary circles are very close. -/
public theorem dist_le_of_controlled_atlas_lift {N E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace Plane N]
    {X G : N → E} {W : Set N} {ρ H R r b : ℝ} {c : E2}
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hH : 1 ≤ H) (hr : 0 < r) (hb : b < R)
    (hvel : ∀ γ : ℝ → N, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ W →
      DifferentiableAt ℝ (X ∘ γ) t ∧
      ‖deriv (X ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖)
    (f : E2 → N)
    (hctrl : ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall c R →
      ContMDiffAt IR IP ∞ (f ∘ γ) t ∧ ‖deriv (G ∘ f ∘ γ) t‖ ≤ H * ‖deriv γ t‖)
    (hm : MapsTo f (ball c b \ closedBall c r) W)
    {z w : N} (hz : z ∈ f '' ball c b \ f '' closedBall c r)
    (hw : w ∈ f '' ball c b \ f '' closedBall c r) :
    dist (X z) (X w) ≤ 10 * (2 * H) * b := by
  refine dist_le_of_annulus_velocity_image X f hr
    (mul_nonneg zero_le_two (zero_le_one.trans hH)) ?_ hz hw
  intro γ hγ t ht
  obtain ⟨hc, hs⟩ := hctrl γ hγ t (mem_closedBall.mpr (ht.2.trans hb).le)
  obtain ⟨hd, he⟩ := hvel _ t hc (hm ⟨ht.2, not_le.mpr ht.1⟩)
  refine ⟨hd, ?_⟩
  change ‖deriv (X ∘ f ∘ γ) t‖ ≤ _
  linarith only [norm_sub_norm_le (deriv (X ∘ f ∘ γ) t) (deriv (G ∘ f ∘ γ) t), hs, he,
    mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg (deriv (G ∘ f ∘ γ) t))]

variable {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → E} {μ : ℝ → Measure M} {ν : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {θ : E → ℝ} {C L : ℝ} {B : ℝ → ℝ} {Q : Set E} {ε : ℝ}

namespace UnconditionalShrinkerAtlasData

variable (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- Choose disjoint disks and an injective lift on a compact window away from
concentration. Each displacement is normal, with small relative velocity error
on all paths in its domain. Each chart retains a full radius-`R` margin.
Every applicable label agrees, including at intersections of the sheets. -/
public theorem exists_controlled_atlas_lifts_with_normals
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι)
      (R H : ℝ), (∀ j, IsOpen (O j)) ∧ D.atlas.immersion ⁻¹' K ⊆ ⋃ j, O j ∧
      (∀ j, O j ⊆ range (D.atlas.ιMap (label j))) ∧ 0 < R ∧ 1 ≤ H ∧
      ∀ {ζ η : ℝ}, 0 < ζ → 0 < η → ∀ᶠ j in atTop,
        let X := S (D.diag j)
        let G := D.atlas.immersion
        ∃ (V : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
          IsOpen V ∧ IsLocalDiffeomorphOn IP IP ∞ Φ V ∧ InjOn Φ V ∧
          (∀ y ∈ V, dist (X.position (Φ y)) (G y) < ζ) ∧
          (∀ y ∈ V, X.position (Φ y) - G y ∈ TauCeti.normalSubspace IP G y) ∧
          (∀ i, ∀ y ∈ V ∩ O i, Φ y ∈ D.compSet (label i) j) ∧
          (∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
            DifferentiableAt ℝ (X.position ∘ Φ ∘ γ) t ∧
            ‖deriv (X.position ∘ Φ ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖) ∧
          ∃ (m : ℕ) (e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2)
            (c : Fin m → E2) (r : Fin m → ℝ),
            (∀ i, ContMDiffOn IP I2 ∞ (e i) (e i).source) ∧
            (∀ i, ContMDiffOn I2 IP ∞ (e i).symm (e i).target) ∧
            (∀ i, 0 < r i ∧ r i < R) ∧ (∑ i, r i) < η ∧
            Pairwise (Disjoint on fun i ↦ (e i).symm '' closedBall (c i) (r i)) ∧
            G ⁻¹' K \ (⋃ i, (e i).symm '' closedBall (c i) (r i)) ⊆ V ∧
            ∀ i, closedBall (c i) R ⊆ (e i).target ∧
              (∀ z ∈ closedBall (c i) R, ∀ w ∈ closedBall (c i) R,
                dist (G ((e i).symm z)) (G ((e i).symm w)) ≤ H * dist z w) ∧
              ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall (c i) R →
                ContMDiffAt IR IP ∞ ((e i).symm ∘ γ) t ∧
                ‖deriv (G ∘ (e i).symm ∘ γ) t‖ ≤ H * ‖deriv γ t‖ := by
  obtain ⟨_, _, J, _, P, hp, _, _, hJ, _, hs⟩ :=
    D.exists_compactSubsurface_preimage hQ hε hK hKQ 0
  have hP := hp.trans interior_subset
  obtain ⟨_, m, e, Z, R, hR, he, he', hZ, n, O, label, ho, hcov, hsub, htail⟩ :=
    D.exists_controlled_subsurface_lifts hsel J P hJ hs hρ.1
  obtain ⟨H, hH, hspeed⟩ := exists_compact_chart_speed e he' Z (fun i ↦ (hZ i).1)
    (fun i ↦ (hZ i).2) D.atlas.immersion D.atlas.contMDiff_immersion
  refine ⟨n, O, label, R, H, ho, hP.trans hcov, hsub, hR, hH, ?_⟩
  intro ζ η hζ hη
  filter_upwards [htail hζ hη] with j hj
  intro X G
  obtain ⟨_, V, Φ, hV, _, _, hsm, hinj, _, _, _, _, _, _, _, hpos, hlabel, hA,
    ⟨l, hl, hpw, hmiss, hsum⟩, himg, d, hd, hn⟩ := hj
  have hloc : IsLocalDiffeomorphOn IP IP ∞ Φ V := by
    exact isLocalDiffeomorphOn_of_diffeomorph_opens d hd
  refine ⟨V, Φ, hV, hloc, hinj, fun y hy ↦ (hpos y hy).1, ?_, hlabel, ?_, ?_⟩
  · intro y hy
    have h := hn (d ⟨y, hy⟩)
    rw [d.symm_apply_apply, hd] at h
    exact h
  · intro γ u hγ hu
    obtain ⟨A, hdiff, heq, hclose⟩ := hA _ hu
    have hc : ContMDiffAt IR IP ∞ (Φ ∘ γ) u :=
      (hsm.contMDiffAt (hV.mem_nhds hu)).comp u hγ
    exact velocity_error_of_retraction X (hsel.1.2.2.2.1 (D.diag j)).2.2.2.2.1
      hc hdiff (hγ.continuousAt.eventually heq) hclose hρ.1.le hρ.2
  · obtain ⟨hi, hpairs, hcover, hr⟩ := indexed_multiChart_closedBalls_cover
      (e := e) (K := Z) (R := R) l l (fun b hb ↦ by
        obtain ⟨h, hh, hm, ht⟩ := hl b hb
        exact ⟨h, hh, hm, (closedBall_subset_closedBall hh.le).trans ht⟩) hpw le_rfl hsum
    refine ⟨l.length, fun i ↦ e l[i].1, fun i ↦ l[i].2.1, fun i ↦ l[i].2.2, fun i ↦ he _,
      fun i ↦ he' _, fun i ↦ ⟨(hi i).1, (hi i).2.1⟩, hr, fun i j hij ↦ hpairs i j hij,
      fun y hy ↦ hmiss ⟨hP hy.1, fun hm ↦ hy.2 (hcover hm)⟩,
      fun i ↦ hspeed _ _ _ (hi i).1 (hi i).2.1 (hi i).2.2.1⟩

/-- On each compact ambient window off the concentration set, choose
disjoint disks and an injective lift with small relative velocity error
on all paths in its domain. Each chart retains a full radius-`R` margin.
Every applicable label agrees, including at intersections of the sheets. -/
public theorem exists_controlled_atlas_lifts
    (hsel : HasGaussianBlowupSelection F μ y T k t S W (ν (-1)) Λ C B)
    (hQ : HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B)
    (hε : ε ∈ Ioc 0 (branchedConcentrationThreshold L))
    {K : Set E} (hK : IsCompact K) (hKQ : K ⊆ Qᶜ)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ (n : ℕ) (O : Fin n → Set D.atlas.manifold) (label : Fin n → D.atlas.ι)
      (R H : ℝ), (∀ j, IsOpen (O j)) ∧ D.atlas.immersion ⁻¹' K ⊆ ⋃ j, O j ∧
      (∀ j, O j ⊆ range (D.atlas.ιMap (label j))) ∧ 0 < R ∧ 1 ≤ H ∧
      ∀ {ζ η : ℝ}, 0 < ζ → 0 < η → ∀ᶠ j in atTop,
        let X := S (D.diag j)
        let G := D.atlas.immersion
        ∃ (V : Set D.atlas.manifold) (Φ : D.atlas.manifold → M),
          IsOpen V ∧ IsLocalDiffeomorphOn IP IP ∞ Φ V ∧ InjOn Φ V ∧
          (∀ y ∈ V, dist (X.position (Φ y)) (G y) < ζ) ∧
          (∀ i, ∀ y ∈ V ∩ O i, Φ y ∈ D.compSet (label i) j) ∧
          (∀ γ : ℝ → D.atlas.manifold, ∀ t, ContMDiffAt IR IP ∞ γ t → γ t ∈ V →
            DifferentiableAt ℝ (X.position ∘ Φ ∘ γ) t ∧
            ‖deriv (X.position ∘ Φ ∘ γ) t - deriv (G ∘ γ) t‖ ≤ 2 * ρ * ‖deriv (G ∘ γ) t‖) ∧
          ∃ (m : ℕ) (e : Fin m → OpenPartialHomeomorph D.atlas.manifold E2)
            (c : Fin m → E2) (r : Fin m → ℝ),
            (∀ i, ContMDiffOn IP I2 ∞ (e i) (e i).source) ∧
            (∀ i, ContMDiffOn I2 IP ∞ (e i).symm (e i).target) ∧
            (∀ i, 0 < r i ∧ r i < R) ∧ (∑ i, r i) < η ∧
            Pairwise (Disjoint on fun i ↦ (e i).symm '' closedBall (c i) (r i)) ∧
            G ⁻¹' K \ (⋃ i, (e i).symm '' closedBall (c i) (r i)) ⊆ V ∧
            ∀ i, closedBall (c i) R ⊆ (e i).target ∧
              (∀ z ∈ closedBall (c i) R, ∀ w ∈ closedBall (c i) R,
                dist (G ((e i).symm z)) (G ((e i).symm w)) ≤ H * dist z w) ∧
              ∀ γ : ℝ → E2, ContDiff ℝ ∞ γ → ∀ t, γ t ∈ closedBall (c i) R →
                ContMDiffAt IR IP ∞ ((e i).symm ∘ γ) t ∧
                ‖deriv (G ∘ (e i).symm ∘ γ) t‖ ≤ H * ‖deriv γ t‖ := by
  obtain ⟨n, O, label, R, H, ho, hc, hs, hR, hH, htail⟩ :=
    D.exists_controlled_atlas_lifts_with_normals hsel hQ hε hK hKQ hρ
  refine ⟨n, O, label, R, H, ho, hc, hs, hR, hH, ?_⟩
  intro ζ η hζ hη
  filter_upwards [htail hζ hη] with j hj
  intro X G
  obtain ⟨V, Φ, hv, hloc, hinj, hpos, _, hrest⟩ := hj
  exact ⟨V, Φ, hv, hloc, hinj, hpos, hrest⟩

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
