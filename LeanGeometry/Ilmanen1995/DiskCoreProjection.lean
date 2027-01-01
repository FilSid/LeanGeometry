module

public import LeanGeometry.Ilmanen1995.DiskTilt
public import LeanGeometry.Ilmanen1995.DiskProjectionLift
public import LeanGeometry.Ilmanen1995.DiskFirstCollision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Injective projection on the core of a disk at a prescribed scale

No global path or convexity assumption is needed. A first double point would
lift a short projected inward segment in both of its local sheets, contradicting
the minimal maximum radius of such a pair.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Set Topology TauCeti
open scoped InnerProductSpace Manifold ContDiff

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

/-- Single-valued projection to the initial tangent plane, up to 32 times the
positive minimum radius or throughout the entire component if smaller. -/
public theorem disk_core_projection (q : E) (V : Set A.manifold) (z : A.manifold)
    (hz : z ∈ V) (hpos : 0 < ‖A.immersion z - q‖)
    (hmin : ∀ x ∈ V, x ≠ z → ‖A.immersion z - q‖ < ‖A.immersion x - q‖)
    (ho : IsOpen V)
    (hproper : ∀ y ∈ V, ∀ a > 0, IsCompact {x ∈ V | ‖A.immersion x - q‖ ∈ Icc a ‖A.immersion y - q‖})
    (hheight : ∀ x ∈ V, A.annularNormalHeight q x ≤ ‖A.immersion z - q‖ +
      (‖A.immersion x - q‖ - ‖A.immersion z - q‖) / 4)
    (hcurv : ∀ x ∈ V, let i := A.chosenIdx x
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i x)) *
        ‖A.immersion x - q‖ ≤ 1 / 1000000)
    (P : Submodule ℝ E) (hP : Pᗮ = TauCeti.normalSubspace IP A.immersion z) :
    let K := {x ∈ V | ‖A.immersion x - q‖ ≤ 32 * ‖A.immersion z - q‖}
    InjOn (P.starProjection ∘ A.immersion) K ∧
      ∀ x ∈ K, ‖Pᗮ.starProjection -
        (TauCeti.normalSubspace IP A.immersion x).starProjection‖ ≤ 1 / 100 := by
  intro K
  let r (w) := ‖A.immersion w - q‖
  let ρ := r z
  have hρ : 0 < ρ := hpos
  let T (w) := (normalSubspace IP A.immersion w)ᗮ
  let L (w) := (T w).starProjection - P.starProjection
  have he : T z = P := by unfold T; rw [← hP, Submodule.orthogonal_orthogonal]
  have ht (x) (hx : x ∈ K) :
      ‖L x‖ ≤ 1 / (50000 * ρ) * Real.sqrt (r x ^ 2 - ρ ^ 2) := by
    unfold L
    rw [← he]
    exact A.disk_tangent_tilt q V z hpos hmin ho hproper hheight hcurv x hx.1
  have hbound (x) (hx : x ∈ K) : ‖L x‖ ≤ 1 / 100 := by
    refine (ht x hx).trans ?_
    have hs : Real.sqrt (r x ^ 2 - ρ ^ 2) ≤ r x :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, sub_le_self _ (sq_nonneg _)⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hs, show r x ≤ 32 * ρ from hx.2, hρ]
  refine ⟨?_, ?_⟩
  · have hdim : Module.finrank ℝ Plane = Module.finrank ℝ P := by
      let D : Plane →L[ℝ] E := mfderiv IP 𝓘(ℝ, E) A.immersion z
      have he' : D.range = P := (Submodule.orthogonal_orthogonal D.range).symm.trans he
      rw [← he', LinearMap.finrank_range_of_inj (show Injective D.toLinearMap from
        A.injective_mfderiv_immersion z)]
    let g := P.orthogonalProjectionOnto ∘ A.immersion
    have hg : Continuous g := P.orthogonalProjectionOnto.continuous.comp A.continuous_immersion
    have hr : Continuous r := (A.continuous_immersion.sub continuous_const).norm
    have hloc (x) (hx : x ∈ K) := A.projection_local P x hdim (hbound x hx)
    have hlo (x) (hx : x ∈ V) : ρ ≤ r x := by
      by_cases h : x = z
      · rw [h]
      exact (hmin x hx h).le
    have hinj (b) (hb : b ∈ K) : InjOn g {x ∈ V | r x ∈ Icc ρ (r b)} := by
      let S := {x ∈ V | r x ∈ Icc ρ (r b)}
      have hs : S ⊆ K := fun x hx ↦ ⟨hx.1, hx.2.2.trans hb.2⟩
      refine injOn_of_inward_lifts (z := z) (r := r) (hproper b hb.1 ρ hρ) hg hr
        (fun x hx ↦ hmin x hx.1) (fun x hx ↦ (hloc x (hs hx)).exists_mem_nhds_injOn)
        (fun t v ↦ v - t • (v - P.orthogonalProjectionOnto q)) ?_
      intro x hx W hw
      by_cases hxz : x = z
      · subst x
        have heq : g z = P.orthogonalProjectionOnto q := A.projection_zero_at_min q P hz ho hmin hP
        exact Eventually.of_forall fun t ↦ ⟨z, ⟨hx, mem_of_mem_nhds hw⟩, by simp [heq],
          le_rfl, fun h ↦ (h rfl).elim⟩
      have hh : ‖(T x)ᗮ.starProjection (A.immersion x - q)‖ ≤ ρ + (r x - ρ) / 4 := by
        unfold T
        rw [congrArg (fun S : Submodule ℝ E ↦ S.starProjection)
          (Submodule.orthogonal_orthogonal (normalSubspace IP A.immersion x))]
        exact hheight x hx.1
      obtain ⟨hd, hdu⟩ := core_radial_speed hρ (hmin x hx.1 hxz) hh
      have hu : 0 < ‖(T x).starProjection (A.immersion x - q)‖ := by linarith only [hd,hdu]
      have hb' : ‖L x‖ * r x ≤ ‖(T x).starProjection (A.immersion x - q)‖ / 100 := by
        refine (mul_le_mul_of_nonneg_left (show r x ≤ 32 * ρ from (hs hx).2)
          (norm_nonneg _)).trans ?_
        have hp := ht x (hs hx)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hp
        change Real.sqrt (r x ^ 2 - ρ ^ 2) ≤ 2 * ‖(T x).starProjection (A.immersion x - q)‖ at hdu
        linarith only [hp, hdu, hu]
      have hnear := A.inward_projection_lift q P x (hloc x (hs hx)) hu (hbound x (hs hx))
        hb' (V ∩ W) (inter_mem (ho.mem_nhds hx.1) hw)
      filter_upwards [hnear] with t ht'
      obtain ⟨w, hw', heq, hlt⟩ := ht'
      exact ⟨w, ⟨⟨hw'.1, hlo w hw'.1, hlt.le.trans hx.2.2⟩, hw'.2⟩, heq, hlt.le, fun _ ↦ hlt⟩
    intro x hx y hy hxy
    have heq : g x = g y := Subtype.ext hxy
    rcases le_total (r x) (r y) with h | h
    · exact hinj y hy ⟨hx.1,hlo _ hx.1,h⟩ ⟨hy.1,hlo _ hy.1,le_rfl⟩ heq
    · exact hinj x hx ⟨hx.1,hlo _ hx.1,le_rfl⟩ ⟨hy.1,hlo _ hy.1,h⟩ heq
  · intro x hx
    have heq : Pᗮ.starProjection - (normalSubspace IP A.immersion x).starProjection = L x := by
      unfold L T
      rw [Submodule.starProjection_orthogonal, Submodule.starProjection_orthogonal]
      abel
    rw [heq]
    exact hbound x hx

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
