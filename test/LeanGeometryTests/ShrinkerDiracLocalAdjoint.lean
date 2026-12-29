module

import LeanGeometry.Geometry.Kahler.DiracLocalAdjoint
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Exterior Matrix MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {z : Fin n → ℂ}
    {u v : (Fin n → ℂ) → Finset (Fin n) → ℂ} {L : (Fin n → ℂ) → ℝ}
    (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure]
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

example (L : V → ℝ) (i : Fin n)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    weightedPartial L i (fun y ↦ star (u y) ⬝ᵥ v y) z =
      star (wirtingerBar u z (Pi.single i 1)) ⬝ᵥ v z + star (u z) ⬝ᵥ weightedPartial L i v z :=
  weightedPartial_star_dotProduct L i hu hv

example {K : Set V} (hK : IsCompact K) {g : V → ℂ}
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (h0 : ∀ x ∉ K, g x = 0) :
    Integrable g μ :=
  integrable_of_smooth_on_compact μ hK hg h0

example {K : Set V} (hK : IsCompact K) (hL : ∀ x ∈ K, ContDiffAt ℝ ∞ L x)
    {g : V → ℂ} (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (h0 : ∀ x ∉ K, g x = 0) (i : Fin n) :
    (∫ x, (Real.exp (L x) : ℂ) * weightedPartial L i g x ∂μ) = 0 :=
  integral_exp_weightedPartial_eq_zero μ hK hL hg h0 i

example (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y ↦ star (u y) ⬝ᵥ v y) z :=
  smooth_star_dotProduct hu hv

example {K : Set V} (hK : IsCompact K) (hL : ∀ x ∈ K, ContDiffAt ℝ ∞ L x)
    (hu : ∀ x ∈ K, ContDiffAt ℝ ∞ u x) {Y : Fin n → V → W}
    (hY : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (Y i) x)
    (h0 : ∀ i, ∀ x ∉ K, star (u x) ⬝ᵥ Y i x = 0)
    {A B : V → ℂ} (hA : ∀ x ∈ K, ContDiffAt ℝ ∞ A x) (hB : ∀ x ∈ K, ContDiffAt ℝ ∞ B x)
    (hA0 : ∀ x ∉ K, A x = 0) (hB0 : ∀ x ∉ K, B x = 0)
    (he : ∀ x ∈ K, A x - B x = (Real.exp (L x) : ℂ) *
      ∑ i, (star (wirtingerBar u x (Pi.single i 1)) ⬝ᵥ Y i x +
        star (u x) ⬝ᵥ weightedPartial L i (Y i) x)) :
    (∫ x, A x ∂μ) = ∫ x, B x ∂μ :=
  integral_weighted_pair_eq μ hK hL hu hY h0 hA hB hA0 hB0 he

example (G : V → M n) (L : V → ℝ) (u v : V → W) (z : V) :
    polyPair G L u v z = (Real.exp (L z) : ℂ) * (star (u z) ⬝ᵥ (lift (G z) *ᵥ v z)) := rfl

example (G : V → M n) (L : V → ℝ) (u v : V → W) (z : V) :
    polyBarPair G L u v z = (Real.exp (L z) : ℂ) *
      ∑ i, star (wirtingerBar u z (Pi.single i 1)) ⬝ᵥ (lift (G z) *ᵥ raisedBar G i v z) := rfl

example {G : V → M n} (hG : ContDiffAt ℝ ∞ G z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun y ↦ lift (G y) *ᵥ v y) z :=
  smooth_lift_mulVec hG hv

example {G : V → M n} (hG : ContDiffAt ℝ ∞ G z) (hL : ContDiffAt ℝ ∞ L z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (polyPair G L u v) z :=
  polyPair_smooth hG hL hu hv

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hL : ContDiffAt ℝ ∞ L z) (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (polyBarPair (metricMatrix w e) L u v) z :=
  hw.polyBarPair_smooth e hz hL hu hv

example {G : V → M n} (hG : (G z).IsHermitian) (L : V → ℝ) (u v : V → W) :
    star (polyPair G L u v z) = polyPair G L v u z :=
  polyPair_star hG L u v

example (G : V → M n) (hz : z ∉ tsupport u) : polyDolbeault G u z = 0 :=
  polyDolbeault_eq_zero_of_notMem_tsupport G hz

example (L : V → ℝ) (hz : z ∉ tsupport u) : polyCodifferential L u z = 0 :=
  polyCodifferential_eq_zero_of_notMem_tsupport L hz

example (G : V → M n) (L : V → ℝ) (hz : z ∉ tsupport u) : polyDirac G L u z = 0 :=
  polyDirac_eq_zero_of_notMem_tsupport G L hz

example (G : V → M n) (L : V → ℝ) (u : V → W) :
    tsupport (polyDirac G L u) ⊆ tsupport u :=
  tsupport_polyDirac_subset G L u

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target) (u v : V → W) :
    let G := metricMatrix w e
    star (polyDolbeault G u z) ⬝ᵥ (lift (G z) *ᵥ v z) =
      ∑ i, star (wirtingerBar u z (Pi.single i 1)) ⬝ᵥ
        (lift (G z) *ᵥ (annihilate i *ᵥ v z)) :=
  hw.polyDolbeault_pair e hz u v

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (L : V → ℝ) (hv : DifferentiableAt ℝ v z) :
    let G := metricMatrix w e
    lift (G z) *ᵥ polyCodifferential L v z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ (annihilate i *ᵥ v y)) z) :=
  hw.lift_polyCodifferential e hz L hv

example (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyDolbeault G u) v z ∂μ) =
      ∫ z, polyPair G L u (polyCodifferential L v) z ∂μ :=
  hw.integral_polyDolbeault μ e hL hu hv hc hs

example (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyCodifferential L u) v z ∂μ) =
      ∫ z, polyPair G L u (polyDolbeault G v) z ∂μ :=
  hw.integral_polyCodifferential μ e hL hu hv hc hs

example (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyDirac G L u) v z ∂μ) =
      ∫ z, polyPair G L u (polyDirac G L v) z ∂μ :=
  hw.integral_polyDirac μ e hL hu hv hc hs

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L u (polyDirac G L (polyDirac G L v)) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ :=
  hw.integral_polyDirac_sq_of_ricci_add_ddC_eq μ hRic e hu hv hc hs

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L (polyDirac G L u) (polyDirac G L v) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ :=
  hw.integral_polyDirac_pair_of_ricci_add_ddC_eq μ hRic e hu hv hc hs

variable [T3Space X]

example (hr : IsKahlerRicciShrinker w f a)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L u (polyDirac G L (polyDirac G L v)) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ :=
  hr.integral_polyDirac_sq μ e hu hv hc hs

example (hr : IsKahlerRicciShrinker w f a)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L (polyDirac G L u) (polyDirac G L v) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ :=
  hr.integral_polyDirac_pair μ e hu hv hc hs

assert_no_sorry LeanGeometry.Kahler.weightedPartial_star_dotProduct
assert_no_sorry LeanGeometry.Kahler.integrable_of_smooth_on_compact
assert_no_sorry LeanGeometry.Kahler.integral_exp_weightedPartial_eq_zero
assert_no_sorry LeanGeometry.Kahler.smooth_star_dotProduct
assert_no_sorry LeanGeometry.Kahler.integral_weighted_pair_eq
assert_no_sorry LeanGeometry.Kahler.polyPair
assert_no_sorry LeanGeometry.Kahler.polyBarPair
assert_no_sorry LeanGeometry.Kahler.smooth_lift_mulVec
assert_no_sorry LeanGeometry.Kahler.polyPair_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyBarPair_smooth
assert_no_sorry LeanGeometry.Kahler.polyPair_star
assert_no_sorry LeanGeometry.Kahler.polyDolbeault_eq_zero_of_notMem_tsupport
assert_no_sorry LeanGeometry.Kahler.polyCodifferential_eq_zero_of_notMem_tsupport
assert_no_sorry LeanGeometry.Kahler.polyDirac_eq_zero_of_notMem_tsupport
assert_no_sorry LeanGeometry.Kahler.tsupport_polyDirac_subset
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyDolbeault_pair
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.lift_polyCodifferential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_polyDolbeault
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_polyCodifferential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_polyDirac
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.integral_polyDirac_sq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.integral_polyDirac_pair

assert_no_sorry IsPositiveForm.integral_polyDirac_sq_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.integral_polyDirac_pair_of_ricci_add_ddC_eq
