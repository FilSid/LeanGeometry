module

public import LeanGeometry.Ilmanen1995.BranchDensity
public import LeanGeometry.Ilmanen1995.ConformalPunctureFilling
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Comparing the differential branch locus with the analytic order -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology TauCeti
open scoped ContDiff Manifold InnerProductSpace

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {c : ℝ}

/-- The derivative of a conformal map with radial leading term is injective
exactly when the order of vanishing of the derivative is zero. -/
public theorem HasRadialFirstTerm.injective_iff {G : ℂ → E} (h : HasRadialFirstTerm G n c) :
    Injective (fderiv ℝ G 0) ↔ n = 0 := by
  constructor
  · intro hi
    by_contra hn
    have hz := (h.first.derivative h.smooth).1 0 (Nat.pos_of_ne_zero hn) 0
    have h0 : fderiv ℝ G 0 = 0 := by simpa only [originTerm, iteratedFDeriv_zero_apply,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] using hz
    exact one_ne_zero (hi (show fderiv ℝ G 0 1 = fderiv ℝ G 0 0 by rw [h0]; rfl))
  · rintro rfl
    have hn : ‖fderiv ℝ G 0‖ = c := by
      simpa [originTerm, iteratedFDeriv_zero_apply] using h.speed 0
    obtain ⟨h₁,h₂⟩ := h.conformal.self_of_nhds
    intro a b hab
    have hl := (clm_norm_orthogonal h₁ h₂ (a - b)).1
    rw [map_sub, hab, sub_self, norm_zero, hn] at hl
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hl.symm).resolve_left h.pos.ne'))

/-- In a conformal chart at a filling point, the geometric definition of a
branch point agrees with positivity of the order of the derivative. -/
public theorem HasRadialFirstTerm.isBranchPoint_iff {X : Type*} [TopologicalSpace X]
    [cX : ChartedSpace ℂ X] [IsManifold IC ∞ X] {θ : X → E} {x : X}
    {e : OpenPartialHomeomorph X ℂ}
    (h : HasRadialFirstTerm (fun z : ℂ ↦ θ (e.symm (z + e x)) - θ x) n c)
    (hθ : MDifferentiableAt IC 𝓘(ℝ,E) θ x) (he : e ∈ IsManifold.maximalAtlas IC ∞ X)
    (hx : x ∈ e.source) :
    letI : ChartedSpace (ℝ × ℝ) X := @chartedSpacePlaneOfComplex X _ cX
    IsBranchPoint θ x ↔ 0 < n := by
  let _ : ChartedSpace (ℝ × ℝ) X := @chartedSpacePlaneOfComplex X _ cX
  have hs : e.MDifferentiable IC IC :=
    ⟨fun _ hy ↦ ((contMDiffAt_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      fun _ hy ↦ ((contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩
  have hb := hs.symm.mfderiv_bijective (e.map_source hx)
  have heq := h.injective_iff
  have htrans : fderiv ℝ (fun z : ℂ ↦ θ (e.symm (z + e x)) - θ x) 0 =
      fderiv ℝ (θ ∘ e.symm) (e x) := by
    rw [fderiv_sub_const]
    change fderiv ℝ (fun z : ℂ ↦ (θ ∘ e.symm) (z + e x)) 0 = _
    rw [fderiv_comp_add_right, zero_add]
  have hcomp : mfderiv IC 𝓘(ℝ,E) (θ ∘ e.symm) (e x) =
      (mfderiv IC 𝓘(ℝ,E) θ (e.symm (e x))).comp (mfderiv IC IC e.symm (e x)) :=
    mfderiv_comp _ (by rwa [e.left_inv hx]) ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)).mdifferentiableAt (by simp))
  have hder : mfderiv IC 𝓘(ℝ,E) (θ ∘ e.symm) (e x) = fderiv ℝ (θ ∘ e.symm) (e x) :=
    mfderiv_eq_fderiv
  rw [htrans, ← hder, hcomp, e.left_inv hx] at heq
  rw [IsBranchPoint, injective_mfderiv_IP_iff_IC, Nat.pos_iff_ne_zero, Ne, ← heq]
  apply not_congr
  refine ⟨fun hi ↦ hi.comp hb.1, ?_⟩
  intro hi a b hab
  obtain ⟨u,rfl⟩ := hb.2 a
  obtain ⟨v,rfl⟩ := hb.2 b
  exact congrArg _ (hi hab)

end LeanGeometry.Ilmanen1995
