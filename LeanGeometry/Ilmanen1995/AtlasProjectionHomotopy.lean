module

public import LeanGeometry.Ilmanen1995.CompactAtlasProjection
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! # Projecting the straight displacement back onto a labelled sheet

Ilmanen (1995), p. 24. The homotopy stays in the regular atlas and is
constant on the entire region of normal displacements. The source can be
a compact cut with boundary, or any space of material points.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Filter Function Metric Set Topology
open scoped ContDiff Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E)

/-- Fix a radius before choosing the source, approximating map and continuous sheet
labels. Time zero is the nearest-point map, locally computed by a smooth function
of ambient position. Time one is the prescribed label. -/
public theorem exists_uniform_projection_homotopy
    {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∀ {X : Type*} [TopologicalSpace X] (f : X → A.manifold) (F : X → E),
      Continuous f → Continuous F →
      (∀ x, f x ∈ K) → (∀ x, dist (F x) (A.immersion (f x)) < ε) →
      ∃ H : unitInterval × X → A.manifold, Continuous H ∧
        (∀ x, H (1, x) = f x) ∧
        (∀ x, F x - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x) →
          ∀ t, H (t, x) = f x) ∧
        (∀ t x, dist (A.immersion (H (t, x))) (A.immersion (f x)) ≤
          2 * (1 - (t : ℝ)) * dist (F x) (A.immersion (f x))) ∧
        ∀ x, ∃ (U : Set A.manifold) (p : E → A.manifold),
          IsOpen U ∧ f x ∈ U ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (F x) ∧
          ∀ᶠ y in 𝓝 x, H (0, y) = p (F y) ∧ H (0, y) ∈ U ∧
            F y - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
            ∀ w ∈ U, w ≠ H (0, y) →
              dist (F y) (A.immersion (H (0, y))) < dist (F y) (A.immersion w) := by
  obtain ⟨ε, hε, P, s, V, U, p, hcov, h⟩ := A.exists_uniform_nearest_projection hK
  refine ⟨ε, hε, ?_⟩
  intro X _ f F hf hF hfK hclose
  let G := A.immersion ∘ f
  let Z (u : unitInterval × X) := G u.2 + (1 - (u.1 : ℝ)) • (F u.2 - G u.2)
  let H (u : unitInterval × X) := P (f u.2) (Z u)
  have hG : Continuous G := A.continuous_immersion.comp hf
  have hZ : Continuous Z := (hG.comp continuous_snd).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hF.comp continuous_snd).sub (hG.comp continuous_snd)))
  have hdist (t : unitInterval) (x) :
      dist (Z (t, x)) (G x) = (1 - (t : ℝ)) * dist (F x) (G x) := by
    simp only [Z, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  have hb (t : unitInterval) (x) : Z (t, x) ∈ ball (A.immersion (f x)) ε := by
    apply mem_ball.mpr
    rw [show A.immersion (f x) = G x from rfl, hdist]
    exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ t.2.1)).trans_lt (hclose x)
  have hfix (t : unitInterval) (x) (hn : Z (t, x) - G x ∈
      TauCeti.normalSubspace IP A.immersion (f x)) : H (t, x) = f x := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov (hfK x))
    exact ((h i hi).2.2.2 _ hx _ (hb t x)).2.2.2.2.2 hn
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨t, x⟩
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov (hfK x))
    have hp := ((h i hi).2.2.2 _ hx _ (hb t x)).2.1.continuousAt
    apply (hp.comp (hZ.continuousAt (x := (t, x)))).congr_of_eventuallyEq
    filter_upwards [(hf.comp continuous_snd).continuousAt.eventually
      ((h i hi).1.eventually_mem hx)] with u hu
    exact ((h i hi).2.2.2 _ hu _ (hb u.1 u.2)).1
  · intro x
    apply hfix
    simp [Z]
  · intro x hn t
    apply hfix
    simp only [Z, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hn
  · intro t x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov (hfK x))
    have hmin := ((h i hi).2.2.2 _ hx _ (hb t x)).2.2.2.2.1
    have hm : dist (Z (t, x)) (A.immersion (H (t, x))) ≤ dist (Z (t, x)) (G x) := by
      by_cases he : f x = H (t, x)
      · rw [← he]; exact le_rfl
      exact (hmin _ ((h i hi).2.1 hx) he).le
    apply (dist_triangle _ (Z (t, x)) _).trans
    rw [dist_comm _ (Z (t, x)), mul_assoc, show A.immersion (f x) = G x from rfl, ← hdist]
    exact (add_le_add_left hm _).trans_eq (two_mul _).symm
  intro x
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov (hfK x))
  have hzero (y) : Z (0, y) = F y := by simp [Z]
  refine ⟨U i, p i, (h i hi).2.2.1, (h i hi).2.1 hx,
    ((h i hi).2.2.2 _ hx _ (mem_ball.mpr (hclose x))).2.1, ?_⟩
  filter_upwards [hf.continuousAt.eventually ((h i hi).1.eventually_mem hx)] with y hy
  obtain ⟨he, _, hu, hn, hm, _⟩ := (h i hi).2.2.2 _ hy _ (mem_ball.mpr (hclose y))
  simp only [H, hzero]
  exact ⟨he, hu, hn, hm⟩

/-- On a fixed domain, choose a radius independently of both maps. Time zero is the nearest-point map, locally computed by a smooth function
of ambient position. Time one is the prescribed label. -/
public theorem exists_nearest_projection_homotopy {X : Type*} [TopologicalSpace X]
    {K : Set A.manifold} (hK : IsCompact K) :
    ∃ ε > 0, ∀ (f : X → A.manifold) (F : X → E), Continuous f → Continuous F →
      (∀ x, f x ∈ K) → (∀ x, dist (F x) (A.immersion (f x)) < ε) →
      ∃ H : unitInterval × X → A.manifold, Continuous H ∧
        (∀ x, H (1, x) = f x) ∧
        (∀ x, F x - A.immersion (f x) ∈ TauCeti.normalSubspace IP A.immersion (f x) →
          ∀ t, H (t, x) = f x) ∧
        (∀ t x, dist (A.immersion (H (t, x))) (A.immersion (f x)) ≤
          2 * (1 - (t : ℝ)) * dist (F x) (A.immersion (f x))) ∧
        ∀ x, ∃ (U : Set A.manifold) (p : E → A.manifold),
          IsOpen U ∧ f x ∈ U ∧ ContMDiffAt 𝓘(ℝ, E) IP ∞ p (F x) ∧
          ∀ᶠ y in 𝓝 x, H (0, y) = p (F y) ∧ H (0, y) ∈ U ∧
            F y - A.immersion (H (0, y)) ∈ TauCeti.normalSubspace IP A.immersion (H (0, y)) ∧
            ∀ w ∈ U, w ≠ H (0, y) →
              dist (F y) (A.immersion (H (0, y))) < dist (F y) (A.immersion w) := by
  obtain ⟨ε, hε, h⟩ := A.exists_uniform_projection_homotopy hK
  exact ⟨ε, hε, fun f F ↦ h f F⟩

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
