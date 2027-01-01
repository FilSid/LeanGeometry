module

public import LeanGeometry.Ilmanen1995.PrescribedComponentBands
public import LeanGeometry.Ilmanen1995.AtlasRadialMinimum
public import LeanGeometry.Ilmanen1995.RadialDichotomy
import LeanGeometry.Ilmanen1995.RegularBranchedLocus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Nested restrictions of a regular annular component

The normalized transport on the full component restricts to every smaller
interval of radii. Its image is the entire inner material component, so the
same branch can be followed even if the chosen base point leaves the ball.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q : E} {r : ℝ}

/-- Each smaller open sublevel of a regular annular component is connected
and nonempty, including when the original chosen point is above that level. -/
public theorem EmbeddedShrinkerChartAtlas.isConnected_inner_annulus
    (A : EmbeddedShrinkerChartAtlas E) (U : TopologicalSpace.Opens A.manifold)
    (hconn : IsConnected (U : Set A.manifold))
    (hr : ∀ x : U, ‖A.immersion x.val - q‖ ∈ Ioo 0 r)
    (hc : ∀ c d : ℝ, 0 < c → d < r → IsCompact {x : U | ‖A.immersion x.val - q‖ ∈ Icc c d})
    (hreg : ∀ y ∈ (U : Set A.manifold),
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC IR (atlasRadialSq A q) y ≠ 0)
    {s : ℝ} (hs : s ∈ Ioc 0 r) :
    IsConnected ((U : Set A.manifold) ∩ A.immersion ⁻¹' ball q s) := by
  let f (x : U) := ‖A.immersion x.val - q‖
  have hf : ContMDiff IP IR ∞ f := by
    intro x
    have h0 : A.immersion x.val - q ≠ 0 := norm_pos_iff.mp (hr x).1
    exact (contDiffAt_norm ℝ h0).contMDiffAt.comp x
      (((A.contMDiff_immersion.comp contMDiff_subtype_val).sub contMDiff_const) x)
  have hnr (x : U) : mvfderiv IP f x ≠ 0 := by
    intro h
    let F : ℝ → ℝ := fun s ↦ s ^ 2 / 2
    have hF : ContDiff ℝ ∞ F := (contDiff_id.pow 2).div_const 2
    have hh := mfderiv_comp x (hF.contMDiff.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    rw [mvfderiv_eq_zero_iff.mp h, ContinuousLinearMap.comp_zero] at hh
    exact (A.regular_radialSq_iff q x.val).mp (hreg _ x.property)
      ((mvfderiv_comp_open_inclusion_eq_zero_iff (A.contMDiff_radialSq q) U x).mp
        (mvfderiv_eq_zero_iff.mpr hh))
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨T,hT,hl,hid,_⟩ := exists_smooth_level_transport hf hnr hr hc
  let g : ℝ × U → A.manifold := Subtype.val ∘ T
  have hsub : Ioo 0 s ⊆ Ioo 0 r := Ioo_subset_Ioo_right hs.2
  have hg : ContinuousOn g (Ioo 0 s ×ˢ univ) :=
    continuous_subtype_val.comp_continuousOn
      (hT.continuousOn.mono (prod_mono hsub (Subset.refl _)))
  have he : (U : Set A.manifold) ∩ A.immersion ⁻¹' ball q s = g '' (Ioo 0 s ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨hy, hys⟩
      let w : U := ⟨y,hy⟩
      have hw : f w < s := by unfold f; rw [← dist_eq_norm]; exact hys
      refine ⟨(f w,w), ⟨⟨(hr w).1,hw⟩, mem_univ _⟩, ?_⟩
      exact congrArg Subtype.val (hid w)
    · rintro ⟨⟨t,w⟩, ⟨ht,_⟩, rfl⟩
      refine ⟨(T (t,w)).property, ?_⟩
      rw [mem_preimage, mem_ball, dist_eq_norm]
      exact (hl t (hsub ht) w).trans_lt ht.2
  rw [he]
  exact ((isConnected_Ioo hs.1).prod isConnected_univ).image _ hg

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}
    (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)

/-- Passing to any smaller punctured half-ball preserves the exact connected
component and radial transversality. The new base point may depend on the radius. -/
public theorem UnconditionalShrinkerAtlasData.nested_regular_component
    (haway : ball q (r / 2) \ {q} ⊆ Qᶜ) {x : D.atlas.manifold}
    (hx : x ∈ D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q}))
    (U : TopologicalSpace.Opens D.atlas.manifold)
    (hU : (U : Set D.atlas.manifold) =
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x)
    (hreg : ∀ y ∈ connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (r / 2) \ {q})) x,
      letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
      mfderiv IC IR (atlasRadialSq D.atlas q) y ≠ 0)
    (s : ℝ) (hs : s ∈ Ioc 0 r) :
    ∃ y ∈ D.atlas.immersion ⁻¹' (ball q (s / 2) \ {q}),
      connectedComponentIn (D.atlas.immersion ⁻¹' (ball q (s / 2) \ {q})) y =
        (U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' ball q (s / 2) ∧
      ∀ w ∈ (U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' ball q (s / 2),
        letI : ChartedSpace ℂ D.atlas.manifold := atlasChartedSpaceComplex D.atlas
        mfderiv IC IR (atlasRadialSq D.atlas q) w ≠ 0 := by
  let F (t : ℝ) := D.atlas.immersion ⁻¹' (ball q (t / 2) \ {q})
  let V := (U : Set D.atlas.manifold) ∩ D.atlas.immersion ⁻¹' ball q (s / 2)
  have hUF : (U : Set D.atlas.manifold) ⊆ F r := hU.le.trans (connectedComponentIn_subset _ _)
  have hVF : V ⊆ F s := fun _ hu ↦ ⟨hu.2, (hUF hu.1).2⟩
  have hconn : IsConnected (U : Set D.atlas.manifold) := by
    rw [hU]
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  have hr (w : U) : ‖D.atlas.immersion w.val - q‖ ∈ Ioo 0 (r / 2) :=
    ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (hUF w.property).2),
      by rw [← dist_eq_norm]; exact (hUF w.property).1⟩
  have hs' : s / 2 ∈ Ioc 0 (r / 2) := ⟨half_pos hs.1, by linarith [hs.2]⟩
  have hV : IsConnected V := D.atlas.isConnected_inner_annulus U hconn hr
    (D.isCompact_component_radial_band haway hx U hU) (fun w hw ↦ hreg w (hU.le hw)) hs'
  obtain ⟨y,hy⟩ := hV.nonempty
  have hsub : F s ⊆ F r := preimage_mono (sdiff_subset_sdiff_left (ball_subset_ball hs'.2))
  have hm : connectedComponentIn (F s) y ⊆ (U : Set D.atlas.manifold) := by
    rw [hU, connectedComponentIn_eq (hU.le hy.1)]
    exact connectedComponentIn_mono y hsub
  refine ⟨y, hVF hy, Subset.antisymm ?_ (hV.isPreconnected.subset_connectedComponentIn hy hVF),
    fun w hw ↦ hreg w (hU.le hw.1)⟩
  exact fun w hw ↦ ⟨hm hw, (connectedComponentIn_subset (F s) y hw).1⟩

end LeanGeometry.Ilmanen1995
