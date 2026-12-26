/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified 2026-12 by the DifferentialGeometry project (Apache-2.0 §4(b) change notice): adapted to Lean 4.36.0 and Mathlib v4.36.0;
statements unchanged unless listed; see this package's MODIFICATIONS.md. -/
/- Modified by LeanGeometry on 2026-12-26. Keep the chart derivative and regularity names using official results.
See the package MODIFICATIONS.md for the source and checks. -/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

public section

open Bundle Function Manifold Set
open scoped ContDiff Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- An integral curve, read in any fixed extended chart containing its value, solves the
corresponding coordinate ODE. This is the converse direction of
`IsMIntegralCurveAt.of_extChartAt_symm`. -/
theorem IsMIntegralCurveOn.hasDerivAt_extChartAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x} {γ : ℝ → M} {s : Set ℝ} {x : M} {t : ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (ht : t ∈ s) (hs : s ∈ 𝓝 t)
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivAt ((extChartAt I x) ∘ γ)
      (tangentCoordChange I (γ t) x (γ t) (v (γ t))) t :=
  ((hγ t ht).hasMFDerivAt hs).hasDerivAt_extChartAt_comp hsrc

/-- A local integral curve of a `C^1` vector field on a boundaryless manifold is `C^2` at its
initial parameter. -/
theorem IsMIntegralCurveAt.contMDiffAt_two
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] [IsManifold I 2 M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ v t₀)
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t₀ :=
  TauCeti.Manifold.contMDiffAt_two_of_isMIntegralCurveAt hγ hv

namespace IsMIntegralCurve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M]

/-- An integral curve of a `C^n` vector field on a boundaryless smooth manifold is `C^(n + 1)`. -/
theorem contMDiff_succ (n : ℕ) [IsManifold I (n + 1 : ℕ) M]
    {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := (n + 1 : ℕ)) (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n));
      CMDiff n (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I (n + 1 : ℕ) γ :=
  TauCeti.Manifold.contMDiff_succ_of_isMIntegralCurve n hγ hv

/-- An integral curve of an infinitely smooth vector field on a boundaryless smooth manifold is
infinitely smooth. -/
theorem contMDiff [IsManifold I ∞ M] {γ : ℝ → M} {v : (x : M) → TangentSpace I x}
    (hγ : IsMIntegralCurve γ v)
    (hv : CMDiff ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
  TauCeti.Manifold.contMDiff_of_isMIntegralCurve hγ hv

end IsMIntegralCurve
