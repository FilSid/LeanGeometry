module

import LeanGeometry.Geometry.Kahler.DiracBochner
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Exterior Matrix
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {z : Fin n → ℂ}
    {u : (Fin n → ℂ) → Finset (Fin n) → ℂ} {L : (Fin n → ℂ) → ℝ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)

example (G : V → M n) (i : Fin n) (u : V → W) (z : V) :
    raisedBar G i u z = ∑ j, (G z)⁻¹ i j • wirtingerBar u z (Pi.single j 1) := rfl

example (L : V → ℝ) (i : Fin n) (u : V → W) (z : V) :
    weightedPartial L i u z = wirtinger u z (Pi.single i 1) +
      wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single i 1) • u z := rfl

example (e : Chart n X) (f : X → ℝ) (z : V) :
    chartLogWeight w f e z = Real.log (metricMatrix w e z).det.re - f (e.val.symm z) := rfl

example (G : V → M n) (u : V → W) (z : V) :
    polyDolbeault G u z = ∑ i, create i *ᵥ raisedBar G i u z := rfl

example (L : V → ℝ) (u : V → W) (z : V) :
    polyCodifferential L u z = -(∑ i, annihilate i *ᵥ weightedPartial L i u z) := rfl

example (G : V → M n) (L : V → ℝ) (u : V → W) (z : V) :
    polyDirac G L u z = polyDolbeault G u z + polyCodifferential L u z := rfl

section Derivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] {v : (Fin n → ℂ) → F}

example (hL : ContDiffAt ℝ 2 L z) (hv : ContDiffAt ℝ 2 v z) (i : Fin n) :
    DifferentiableAt ℝ (weightedPartial L i v) z :=
  weightedPartial_differentiableAt hL hv i

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hv : ContDiffAt ℝ 2 v z) (i : Fin n) :
    DifferentiableAt ℝ (raisedBar (metricMatrix w e) i v) z :=
  hw.raisedBar_differentiableAt e hz hv i

example (hL : ContDiffAt ℝ ∞ L z) (hv : ContDiffAt ℝ ∞ v z) (i : Fin n) :
    ContDiffAt ℝ ∞ (weightedPartial L i v) z :=
  weightedPartial_smooth hL hv i

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hv : ContDiffAt ℝ ∞ v z) (i : Fin n) :
    ContDiffAt ℝ ∞ (raisedBar (metricMatrix w e) i v) z :=
  hw.raisedBar_smooth e hz hv i

example (L : V → ℝ) (i : Fin n) {c : V → ℂ} (hc : DifferentiableAt ℝ c z)
    (hv : DifferentiableAt ℝ v z) :
    weightedPartial L i (fun y ↦ c y • v y) z =
      wirtinger c z (Pi.single i 1) • v z + c z • weightedPartial L i v z :=
  weightedPartial_smul L i hc hv

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (v : V → F) (j : Fin n) :
    (∑ i, metricMatrix w e z j i • raisedBar (metricMatrix w e) i v z) =
      wirtingerBar v z (Pi.single j 1) :=
  hw.metric_raisedBar e hz v j

example (hL : ContDiffAt ℝ 2 L z) (hv : ContDiffAt ℝ 2 v z) (i k : Fin n) :
    weightedPartial L i (weightedPartial L k v) z =
      weightedPartial L k (weightedPartial L i v) z :=
  weightedPartial_comm hL hv i k

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hv : ContDiffAt ℝ 2 v z) (i k : Fin n) :
    let G := metricMatrix w e
    raisedBar G i (raisedBar G k v) z = raisedBar G k (raisedBar G i v) z :=
  hw.raisedBar_comm e hz hv i k

end Derivatives

example (L : V → ℝ) (i : Fin n) {A : V → Spin n} (hA : DifferentiableAt ℝ A z)
    (hu : DifferentiableAt ℝ u z) :
    weightedPartial L i (fun y ↦ A y *ᵥ u y) z =
      wirtinger A z (Pi.single i 1) *ᵥ u z + A z *ᵥ weightedPartial L i u z :=
  weightedPartial_mulVec L i hA hu

example {A : V → M n} (hA : DifferentiableAt ℝ A z) (hi : IsUnit (A z)) (x : V) :
    wirtinger (fun y ↦ lift (A y)) z x = lift (A z) * infinitesimal ((A z)⁻¹ * wirtinger A z x) :=
  wirtinger_lift_of_isUnit hA hi x

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target) (i : Fin n) :
    wirtinger (fun y ↦ lift (metricMatrix w e y)) z (Pi.single i 1) =
      lift (metricMatrix w e z) * infinitesimal (chernSymbol w e z i) :=
  hw.wirtinger_lift_metricMatrix e hz i

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (polyDolbeault (metricMatrix w e) u) z :=
  hw.polyDolbeault_smooth e hz hu

example (hL : ContDiffAt ℝ ∞ L z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (polyCodifferential L u) z :=
  polyCodifferential_smooth hL hu

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hL : ContDiffAt ℝ ∞ L z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (polyDirac (metricMatrix w e) L u) z :=
  hw.polyDirac_smooth e hz hL hu

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) :
    polyDolbeault (metricMatrix w e) (polyDolbeault (metricMatrix w e) u) z = 0 :=
  hw.polyDolbeault_sq e hz hu

example (hL : ContDiffAt ℝ 2 L z) (hu : ContDiffAt ℝ 2 u z) :
    polyCodifferential L (polyCodifferential L u) z = 0 :=
  polyCodifferential_sq hL hu

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hL : ContDiffAt ℝ 2 L z) (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    polyDirac G L (polyDirac G L u) z = polyDolbeault G (polyCodifferential L u) z +
      polyCodifferential L (polyDolbeault G u) z :=
  hw.polyDirac_sq_mixed e hz hL hu

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (chartLogWeight w f e) z :=
  hw.chartLogWeight_smooth f e hz

variable {a : ℝ}

example (hw : IsPositiveForm w) (e : Chart n X) (hz : z ∈ e.val.target) :
    localDDC (chartLogWeight w f e) z = -(hw.ricci + ddC n X f).val e z :=
  hw.localDDC_chartLogWeight f e hz

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (e : Chart n X) (hz : z ∈ e.val.target) :
    leviMatrix (fderiv ℝ (fderiv ℝ (chartLogWeight w f e)) z) =
      -(a • metricMatrix w e z) :=
  hw.chartLogWeight_levi_of_ricci_add_ddC_eq hRic e hz

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) (i k : Fin n) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    weightedPartial L k (raisedBar G i u) z - raisedBar G i (weightedPartial L k u) z =
      (if k = i then (a : ℂ) • u z else 0) -
        ∑ l, chernSymbol w e z l i k • raisedBar G l u z :=
  hw.weightedPartial_raisedBar_of_ricci_add_ddC_eq hRic e hz hu i k

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    polyDirac G L (polyDirac G L u) z =
      -(∑ i, (infinitesimal (chernSymbol w e z i) *ᵥ raisedBar G i u z +
        weightedPartial L i (raisedBar G i u) z)) +
      (a : ℂ) • (Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z) :=
  hw.polyDirac_sq_connection_of_ricci_add_ddC_eq hRic e hz hu

example (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    lift (G z) *ᵥ polyDirac G L (polyDirac G L u) z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ raisedBar G i u y) z) +
      (a : ℂ) • (lift (G z) *ᵥ (Matrix.diagonal
        (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z)) :=
  hw.polyDirac_sq_of_ricci_add_ddC_eq hRic e hz hu

variable [T3Space X]

example (hs : IsKahlerRicciShrinker w f a) (e : Chart n X) (hz : z ∈ e.val.target) :
    leviMatrix (fderiv ℝ (fderiv ℝ (chartLogWeight w f e)) z) =
      -(a • metricMatrix w e z) :=
  hs.chartLogWeight_levi e hz

example (hs : IsKahlerRicciShrinker w f a) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) (i k : Fin n) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    weightedPartial L k (raisedBar G i u) z - raisedBar G i (weightedPartial L k u) z =
      (if k = i then (a : ℂ) • u z else 0) -
        ∑ l, chernSymbol w e z l i k • raisedBar G l u z :=
  hs.weightedPartial_raisedBar e hz hu i k

example (hs : IsKahlerRicciShrinker w f a) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    polyDirac G L (polyDirac G L u) z =
      -(∑ i, (infinitesimal (chernSymbol w e z i) *ᵥ raisedBar G i u z +
        weightedPartial L i (raisedBar G i u) z)) +
      (a : ℂ) • (Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z) :=
  hs.polyDirac_sq_connection e hz hu

example (hs : IsKahlerRicciShrinker w f a) (e : Chart n X) (hz : z ∈ e.val.target)
    (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    lift (G z) *ᵥ polyDirac G L (polyDirac G L u) z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ raisedBar G i u y) z) +
      (a : ℂ) • (lift (G z) *ᵥ (Matrix.diagonal
        (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z)) :=
  hs.polyDirac_sq e hz hu

assert_no_sorry LeanGeometry.Kahler.raisedBar
assert_no_sorry LeanGeometry.Kahler.weightedPartial
assert_no_sorry LeanGeometry.Kahler.chartLogWeight
assert_no_sorry LeanGeometry.Kahler.polyDolbeault
assert_no_sorry LeanGeometry.Kahler.polyCodifferential
assert_no_sorry LeanGeometry.Kahler.polyDirac
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartLogWeight_smooth
assert_no_sorry LeanGeometry.Kahler.weightedPartial_differentiableAt
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.raisedBar_differentiableAt
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.chartLogWeight_levi
assert_no_sorry LeanGeometry.Kahler.weightedPartial_smul
assert_no_sorry LeanGeometry.Kahler.weightedPartial_comm
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.metric_raisedBar
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.raisedBar_comm
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.weightedPartial_raisedBar
assert_no_sorry LeanGeometry.Kahler.weightedPartial_mulVec
assert_no_sorry LeanGeometry.Kahler.wirtinger_lift_of_isUnit
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyDolbeault_sq
assert_no_sorry LeanGeometry.Kahler.polyCodifferential_sq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyDirac_sq_mixed
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.polyDirac_sq_connection
assert_no_sorry LeanGeometry.Kahler.weightedPartial_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.raisedBar_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyDolbeault_smooth
assert_no_sorry LeanGeometry.Kahler.polyCodifferential_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.polyDirac_smooth
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.wirtinger_lift_metricMatrix
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.polyDirac_sq

assert_no_sorry IsPositiveForm.localDDC_chartLogWeight

assert_no_sorry IsPositiveForm.chartLogWeight_levi_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.weightedPartial_raisedBar_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.polyDirac_sq_connection_of_ricci_add_ddC_eq
assert_no_sorry IsPositiveForm.polyDirac_sq_of_ricci_add_ddC_eq
