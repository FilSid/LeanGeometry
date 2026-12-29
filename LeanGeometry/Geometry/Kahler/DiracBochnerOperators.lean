module

public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Complex.Wirtinger
public import LeanGeometry.LinearAlgebra.DiracExteriorOperators
import LeanGeometry.Geometry.Kahler.InverseMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Dolbeault and Dirac operators in polyvector coordinates

We identify covariant antiholomorphic indices with holomorphic vector indices by
raising them with the metric. Antisymmetrization then uses exterior creation on
the fixed coordinate algebra. The codifferential contracts the holomorphic
derivative weighted by the volume density.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold Matrix.Norms.Elementwise ComplexOrder Topology

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] {z : Fin n → ℂ} {u : (Fin n → ℂ) → F} {L : (Fin n → ℂ) → ℝ}

/-- The coefficient of the antiholomorphic derivative with one index raised. -/
@[expose] noncomputable def raisedBar (G : V → M) (i : Fin n) (u : V → F) (z : V) : F :=
  ∑ j, (G z)⁻¹ i j • wirtingerBar u z (Pi.single j 1)

/-- Holomorphic derivative with the logarithmic derivative of the density added. -/
@[expose] noncomputable def weightedPartial (L : V → ℝ) (i : Fin n) (u : V → F) (z : V) : F :=
  wirtinger u z (Pi.single i 1) + wirtinger (fun y ↦ (L y : ℂ)) z (Pi.single i 1) • u z

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {w : ↥(closedForms n X)}

/-- Local log density for the volume of the metric weighted by `exp (-f)`. -/
@[expose] noncomputable def chartLogWeight (w : ↥(closedForms n X)) (f : X → ℝ)
    (e : Chart n X) (z : V) : ℝ :=
  Real.log (metricMatrix w e z).det.re - f (e.val.symm z)

open LeanGeometry.Exterior
local notation "W" => (Finset (Fin n) → ℂ)

/-- The Dolbeault derivative after raising the antiholomorphic indices. -/
@[expose] noncomputable def polyDolbeault (G : V → M) (u : V → W) (z : V) : W :=
  ∑ i, create i *ᵥ raisedBar G i u z

/-- The negative contraction of the weighted holomorphic derivative. -/
@[expose] noncomputable def polyCodifferential (L : V → ℝ) (u : V → W) (z : V) : W :=
  -(∑ i, annihilate i *ᵥ weightedPartial L i u z)

/-- The sum of the Dolbeault derivative and its weighted codifferential. -/
@[expose] noncomputable def polyDirac (G : V → M) (L : V → ℝ) (u : V → W) (z : V) : W :=
  polyDolbeault G u z + polyCodifferential L u z

section Weight

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

/-- Smoothness of the log weight in the chart. -/
theorem IsPositiveForm.chartLogWeight_smooth (hw : IsPositiveForm w)
    (f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (chartLogWeight w f e) z :=
  ((reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)).log
    (hw.det_pos e hz).ne').sub (smooth_in_chart f e hz)

end Weight

private theorem bar_diff (hu : ContDiffAt ℝ 2 u z) (v : V) :
    DifferentiableAt ℝ (fun y ↦ wirtingerBar u y v) z := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  exact ((hd.clm_apply (differentiableAt_const v)).add
    ((hd.clm_apply (differentiableAt_const (I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹

/-- Differentiability needed to iterate the weighted operator. -/
theorem weightedPartial_differentiableAt (hL : ContDiffAt ℝ 2 L z)
    (hu : ContDiffAt ℝ 2 u z) (i : Fin n) :
    DifferentiableAt ℝ (weightedPartial L i u) z :=
  (differentiableAt_wirtinger hu _).add
    ((differentiableAt_wirtinger (ofRealCLM.contDiff.contDiffAt.comp z hL) _).smul
      (hu.differentiableAt (by simp)))

/-- Differentiability needed to iterate the raised operator. -/
theorem IsPositiveForm.raisedBar_differentiableAt (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) (i : Fin n) :
    DifferentiableAt ℝ (raisedBar (metricMatrix w e) i u) z :=
  DifferentiableAt.fun_sum fun j _ ↦
    ((hw.contDiffAt_inverse_metric_entry e hz i j).differentiableAt (by simp)).smul
      (bar_diff hu _)

end LeanGeometry.Kahler
