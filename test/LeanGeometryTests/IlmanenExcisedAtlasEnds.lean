module

import LeanGeometry.Ilmanen1995.ExcisedAtlasEnds
import LeanGeometry.Ilmanen1995.RadialEndCap
import Mathlib.Tactic.Choose
import Mathlib.Util.AssertNoSorry

/-! # Use the actual radial cap to truncate ends, in real coordinates -/

open LeanGeometry.Ilmanen1995
open Function Filter Metric Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)


example {Y E : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Y → E} (hf : ContMDiff IC 𝓘(ℝ, E) ∞ f) :
    letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
    ContMDiff IP 𝓘(ℝ, E) ∞ f := by
  let _ : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
  exact hf.comp (contMDiff_id_planeOfComplex Y).1

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {Y ι E : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [NormedAddCommGroup E] {f : Y → E} {Q : Set E} {φ : ι → 𝔻* → Y} {c : ι → E} {w : ι → ℝ}

example
    (hf : Continuous f) (havoid : ∀ y, f y ∉ Q)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hat : ∀ i, PunctureFilling.puncturedDiscChart (hφ i) ∈ IsManifold.maximalAtlas IC ∞ Y)
    (hw : ∀ i, 0 < w i)
    (hrad : ∀ i (z : 𝔻*), ‖f (φ i z) - c i‖ = w i * ‖(z : ℂ)‖)
    (hfin : ∀ q ∈ Q, {i | c i = q}.Finite)
    (hT2 : T2Space (PunctureFilling φ))
    (hcont : Continuous (PunctureFilling.extend (φ := φ) f c))
    (hQ : PunctureFilling.extend (φ := φ) f c ⁻¹' Q = range (PunctureFilling.center φ))
    (hcompact : ∀ K : Set E, IsCompact K →
      IsCompact (PunctureFilling.extend (φ := φ) f c ⁻¹' K)) :
    letI : ChartedSpace Plane Y := chartedSpacePlaneOfComplex Y
    ∃ cap : E → ℝ, (∀ q ∈ Q, 0 < cap q) ∧
    ∀ {A a b δ R} {r : E → ℝ}, ExcisedSliceBuffer Q cap A a b δ → R ∈ Ioo a b →
    (∀ q ∈ Q, r q ∈ Ioo (δ / 2) δ) →
    ∃ V U : Opens Y, (V : Set Y) = f ⁻¹' (ball 0 R \ ⋃ q ∈ Q, closedBall q (r q)) ∧
      (U : Set Y) = f ⁻¹' (ball 0 R \ Q) ∧
      ∃ F : Diffeomorph IP IP V U ∞,
        ∀ y : V, (∀ q ∈ A, f y.val ∉ ball q (3 * δ)) → (F y).val = y.val := by
  choose! cap hp hcap hcov using exists_radialEndCap hφ hw hrad hfin hT2 hcont hQ hcompact
  refine ⟨cap, hp, ?_⟩
  intro A a b δ R r H hR hr
  exact H.exists_diffeomorph_punctured hR hr hf havoid hφ hat hw hrad hfin hcap hcov

assert_no_sorry contMDiff_id_planeOfComplex
assert_no_sorry ExcisedSliceBuffer.exists_diffeomorph_punctured
