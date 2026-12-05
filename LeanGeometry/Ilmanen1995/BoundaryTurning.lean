module

public import LeanGeometry.Ilmanen1995.Fenchel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Geodesic curvature and exterior angles in an oriented frame

For the positive boundary orientation, rotating the unit tangent by
`π / 2` in the oriented tangent plane gives the inward unit conormal.
Along a smooth boundary arc the geodesic curvature density equals the
derivative of the tangent angle plus the frame connection coefficient.
-/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit tangent making angle `θ` with the first vector of an
oriented orthonormal frame. -/
@[expose] public noncomputable def frameTangent (e₁ e₂ : E) (θ : ℝ) : E :=
  Real.cos θ • e₁ + Real.sin θ • e₂

/-- The positive quarter-turn of the tangent. For the positive boundary
orientation this is the inward conormal. -/
@[expose] public noncomputable def frameConormal (e₁ e₂ : E) (θ : ℝ) : E :=
  (-Real.sin θ) • e₁ + Real.cos θ • e₂

/-- The signed tangential part of ambient curvature in the prescribed
conormal direction. -/
@[expose] public noncomputable def geodesicCurvature (γ n : ℝ → E) (t : ℝ) : ℝ :=
  ⟪curveCurvatureVector γ t, n t⟫_ℝ

private theorem inner_deriv_self_of_norm_one {e : ℝ → E} {t : ℝ} {v : E}
    (he : HasDerivAt e v t) (hu : ∀ᶠ s in 𝓝 t, ‖e s‖ = 1) : ⟪v, e t⟫_ℝ = 0 := by
  have hEq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 t] (fun s ↦ ‖e s‖ ^ 2) :=
    hu.mono fun _ hs ↦ by simp [hs]
  have h := he.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hEq.symm)
  rw [real_inner_comm]
  linarith

/-- The tangent angle contributes its ordinary derivative to the signed
turning. The other term is the connection coefficient
`⟪e₁′, e₂⟫` of the moving frame. -/
public theorem inner_deriv_frameTangent_eq {e₁ e₂ : ℝ → E} {θ : ℝ → ℝ}
    {t η : ℝ} {v₁ v₂ : E}
    (h₁ : HasDerivAt e₁ v₁ t) (h₂ : HasDerivAt e₂ v₂ t) (hθ : HasDerivAt θ η t)
    (hFrame : ∀ᶠ s in 𝓝 t, ‖e₁ s‖ = 1 ∧ ‖e₂ s‖ = 1 ∧ ⟪e₁ s, e₂ s⟫_ℝ = 0) :
    ⟪deriv (fun s ↦ frameTangent (e₁ s) (e₂ s) (θ s)) t,
      frameConormal (e₁ t) (e₂ t) (θ t)⟫_ℝ = η + ⟪v₁, e₂ t⟫_ℝ := by
  obtain ⟨hn₁, hn₂, h12⟩ := hFrame.self_of_nhds
  have h11 := inner_deriv_self_of_norm_one h₁ (hFrame.mono fun _ hs ↦ hs.1)
  have h22 := inner_deriv_self_of_norm_one h₂ (hFrame.mono fun _ hs ↦ hs.2.1)
  have hZero : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] (fun s ↦ ⟪e₁ s, e₂ s⟫_ℝ) :=
    hFrame.mono fun _ hs ↦ hs.2.2.symm
  have hSum := (HasDerivAt.inner ℝ h₁ h₂).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hZero.symm)
  have h21 : ⟪e₂ t, e₁ t⟫_ℝ = 0 := by rw [real_inner_comm, h12]
  have hv21 : ⟪v₂, e₁ t⟫_ℝ = -⟪v₁, e₂ t⟫_ℝ := by
    rw [real_inner_comm]
    linarith
  have hDer := (hθ.cos.smul h₁).add (hθ.sin.smul h₂)
  have hEq : deriv (fun s ↦ frameTangent (e₁ s) (e₂ s) (θ s)) t = _ := hDer.deriv
  rw [hEq]
  simp only [frameConormal, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h11, h22, hv21, h12, h21, real_inner_self_eq_norm_sq, hn₁, hn₂]
  linear_combination (η + ⟪v₁, e₂ t⟫_ℝ) * Real.sin_sq_add_cos_sq (θ t)

/-- Multiplication by the arclength density turns intrinsic geodesic
curvature into the signed turning of the unit tangent. -/
public theorem geodesicCurvature_mul_speed_eq {γ e₁ e₂ : ℝ → E} {θ : ℝ → ℝ}
    {t η : ℝ} {v₁ v₂ : E} (hγ : deriv γ t ≠ 0)
    (h₁ : HasDerivAt e₁ v₁ t) (h₂ : HasDerivAt e₂ v₂ t) (hθ : HasDerivAt θ η t)
    (hFrame : ∀ᶠ s in 𝓝 t, ‖e₁ s‖ = 1 ∧ ‖e₂ s‖ = 1 ∧ ⟪e₁ s, e₂ s⟫_ℝ = 0)
    (hT : (fun s ↦ NormedSpace.normalize (deriv γ s)) =ᶠ[𝓝 t]
      (fun s ↦ frameTangent (e₁ s) (e₂ s) (θ s))) :
    geodesicCurvature γ (fun s ↦ frameConormal (e₁ s) (e₂ s) (θ s)) t * ‖deriv γ t‖ =
      η + ⟪v₁, e₂ t⟫_ℝ := by
  have hCoeff := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hγ)
  rw [geodesicCurvature, curveCurvatureVector, real_inner_smul_left, mul_right_comm,
    hCoeff, one_mul, hT.deriv_eq]
  exact inner_deriv_frameTangent_eq h₁ h₂ hθ hFrame

/-- The integral of signed geodesic curvature along a regular arc is the
change in its real tangent angle plus the integral of the frame connection
coefficient along the same arc. -/
public theorem integral_geodesicCurvature_eq {γ e₁ e₂ : ℝ → E} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (he₁ : ContDiff ℝ 1 e₁) (he₂ : ContDiff ℝ 1 e₂) (hθ : ContDiff ℝ 1 θ)
    (hγ : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (hFrame : ∀ t ∈ Icc a b, ‖e₁ t‖ = 1 ∧ ‖e₂ t‖ = 1 ∧ ⟪e₁ t, e₂ t⟫_ℝ = 0)
    (hT : ∀ t ∈ Icc a b,
      NormedSpace.normalize (deriv γ t) = frameTangent (e₁ t) (e₂ t) (θ t)) :
    (∫ t in a..b,
      geodesicCurvature γ (fun s ↦ frameConormal (e₁ s) (e₂ s) (θ s)) t * ‖deriv γ t‖) =
      θ b - θ a + (∫ t in a..b, ⟪deriv e₁ t, e₂ t⟫_ℝ) := by
  have hDerθ := hθ.differentiable (by norm_num)
  have hIntθ : IntervalIntegrable (deriv θ) volume a b :=
    hθ.continuous_deriv_one.intervalIntegrable a b
  have hIntω : IntervalIntegrable (fun t ↦ ⟪deriv e₁ t, e₂ t⟫_ℝ) volume a b :=
    (he₁.continuous_deriv_one.inner he₂.continuous).intervalIntegrable a b
  calc
    _ = ∫ t in a..b, deriv θ t + ⟪deriv e₁ t, e₂ t⟫_ℝ := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro t ht
      have hNhds := Ioo_mem_nhds ht.1 ht.2
      exact geodesicCurvature_mul_speed_eq (hγ t (Ioo_subset_Icc_self ht))
        ((he₁.differentiable (by norm_num) t).hasDerivAt)
        ((he₂.differentiable (by norm_num) t).hasDerivAt) (hDerθ t).hasDerivAt
        (Filter.mem_of_superset hNhds fun s hs ↦ hFrame s (Ioo_subset_Icc_self hs))
        (Filter.mem_of_superset hNhds fun s hs ↦ hT s (Ioo_subset_Icc_self hs))
    _ = _ := by
      rw [intervalIntegral.integral_add hIntθ hIntω,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hθ.continuous.continuousOn
          (fun t _ ↦ (hDerθ t).hasDerivAt) hIntθ]

/-- The outgoing tangent has the indicated cosine and signed sine in the
incoming tangent–conormal frame. Thus the sign of the sine distinguishes
the two turning directions. -/
public theorem frameCorner_cos_sin {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (α β : ℝ) :
    Real.cos (β - α) = ⟪frameTangent e₁ e₂ α, frameTangent e₁ e₂ β⟫_ℝ ∧
    Real.sin (β - α) = ⟪frameConormal e₁ e₂ α, frameTangent e₁ e₂ β⟫_ℝ := by
  have h₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, h₁₂]
  constructor
  · simp only [frameTangent, Real.cos_sub, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h₁, h₂,
      h₁₂, h₂₁]
    ring
  · simp only [frameTangent, frameConormal, Real.sin_sub, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h₁, h₂,
      h₁₂, h₂₁]
    ring

/-- A real angle with the corner's cosine and signed sine represents the
same oriented angle as outgoing phase minus incoming phase. -/
public theorem frameCorner_angle_eq {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {α β φ : ℝ}
    (hcos : Real.cos φ = ⟪frameTangent e₁ e₂ α, frameTangent e₁ e₂ β⟫_ℝ)
    (hsin : Real.sin φ = ⟪frameConormal e₁ e₂ α, frameTangent e₁ e₂ β⟫_ℝ) :
    (φ : Real.Angle) = ((β - α : ℝ) : Real.Angle) := by
  obtain ⟨hc, hs⟩ := frameCorner_cos_sin h₁ h₂ h₁₂ α β
  exact Real.Angle.cos_sin_inj (hcos.trans hc.symm) (hsin.trans hs.symm)

/-- The signed turning at a corner has a unique representative in
`(-π, π]`. It is the principal value of the difference of the two
tangent phases. -/
public theorem frameCorner_angle_toReal {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {α β φ : ℝ}
    (hcos : Real.cos φ = ⟪frameTangent e₁ e₂ α, frameTangent e₁ e₂ β⟫_ℝ)
    (hsin : Real.sin φ = ⟪frameConormal e₁ e₂ α, frameTangent e₁ e₂ β⟫_ℝ)
    (hφ : φ ∈ Ioc (-Real.pi) Real.pi) :
    φ = (((β - α : ℝ) : Real.Angle)).toReal := by
  have h := congrArg Real.Angle.toReal (frameCorner_angle_eq h₁ h₂ h₁₂ hcos hsin)
  rwa [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hφ] at h

/-- In a single frame along a finite family of closed oriented edge chains,
edge phase changes and compatible corner turns add to an integer multiple
of `2π`. The permutation sends each edge to its successor. -/
public theorem sum_tangentAngle_changes_add_corners_eq_int_mul_two_pi
    {ι : Type*} [Fintype ι] (next : Equiv.Perm ι) (start finish corner : ι → ℝ)
    (hCorner : ∀ i, (corner i : Real.Angle) = ((start (next i) - finish i : ℝ) : Real.Angle)) :
    ∃ winding : ℤ,
      (∑ i, (finish i - start i + corner i)) = (winding : ℝ) * (2 * Real.pi) := by
  have hTerm (i : ι) :
      ((finish i - start i + corner i : ℝ) : Real.Angle) =
        Real.Angle.coeHom (start (next i)) - Real.Angle.coeHom (start i) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_sub, hCorner, Real.Angle.coe_sub]
    change _ = ((start (next i) : ℝ) : Real.Angle) - ((start i : ℝ) : Real.Angle)
    abel
  have hTotal : ((∑ i, (finish i - start i + corner i) : ℝ) : Real.Angle) = 0 := by
    change Real.Angle.coeHom (∑ i, (finish i - start i + corner i)) = 0
    rw [map_sum]
    simp_rw [show ∀ x : ℝ, Real.Angle.coeHom x = (x : Real.Angle) from fun _ ↦ rfl, hTerm]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp next (fun i ↦ Real.Angle.coeHom (start i)), sub_self]
  obtain ⟨winding, h⟩ := Real.Angle.coe_eq_zero_iff.mp hTotal
  exact ⟨winding, by simpa only [zsmul_eq_mul] using h.symm⟩

end LeanGeometry.Ilmanen1995
