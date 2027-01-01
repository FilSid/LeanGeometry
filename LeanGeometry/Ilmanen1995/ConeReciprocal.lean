module

public import LeanGeometry.Ilmanen1995.ShiftedFlux
public import LeanGeometry.Ilmanen1995.MaterialMeanCurvatureNormality
import all LeanGeometry.Ilmanen1995.ShiftedFlux
import all LeanGeometry.Ilmanen1995.SignedShellFlux
import all LeanGeometry.Ilmanen1995.ExteriorShellCoarea
import all LeanGeometry.Ilmanen1995.ReciprocalDivergence
import all LeanGeometry.Ilmanen1995.TruncatedReciprocalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # The cone integral controls the truncated reciprocal variation -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} (K : S.RadialCoareaKernel y 1)
    [BorelSpace M] [T2Space M]

local notation "J" => Ioo (1:ℝ) 2
local notation "rad" => fun x : M ↦ ‖S.position x-y‖
local notation "shell" => (rad) ⁻¹' J
local notation "outer" => S.position ⁻¹' Metric.closedBall y 2

variable [SecondCountableTopology M] [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E]
    {r b d ε δ : ℝ}

local notation "cone" => fun (z : E) (x : M) ↦
  |⟪K.gradient x,S.position x-z⟫_ℝ| / (‖K.gradient x‖ * ‖S.position x-z‖^2)
local notation "recip" => fun (z : E) (b d : ℝ) (p : E) ↦
  reciprocalTest (b^2) d⁻¹ d (‖p-z‖^2) • (p-z)

omit [FiniteDimensional ℝ E] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
    [IsManifold IP ∞ M] [MeasurableSpace E] [BorelSpace E] in
private theorem exteriorPair_bound {z : E} (hb : 0 < b) (hd : 0 < d)
    {x : M} (hx : S.position x ≠ z) :
    ‖exteriorPair K ((recip) z b d) x‖ ≤ (cone) z x := by
  obtain ⟨_,hle,hpos,_⟩ := reciprocalTest_data (sq_pos_of_pos hb) (inv_pos.mpr hd) hd
    (‖S.position x-z‖^2)
  have h0 : 0 < ‖S.position x-z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hu := hpos.2.trans (one_div_le_one_div_of_le h0 hle)
  dsimp only
  rw [exteriorPair,Real.norm_eq_abs,abs_div,abs_norm,real_inner_smul_right,abs_mul,
    abs_of_nonneg hpos.1,mul_comm ‖K.gradient x‖,← div_div]
  gcongr
  simpa only [div_eq_mul_inv,mul_comm,one_mul,mul_one] using
    mul_le_mul_of_nonneg_right hu (abs_nonneg ⟪K.gradient x,S.position x-z⟫_ℝ)

private theorem cone_reciprocal_ae (z : E) (hb : 0 < b) (hd : 0 < d) :
    ∀ᵐ r ∂volume.restrict J, ∀ A Z : Set M, IsCompact A → IsCompact Z → Disjoint A Z →
      S.position ⁻¹' Metric.closedBall y r = A ∪ Z → z ∈ Metric.ball y r →
      IntegrableOn ((cone) z) A (K.exteriorSlice r) →
      (∫ x in A, coneWork S ((recip) z b d) x ∂S.area) ≤
        ∫ x in A, (cone) z x ∂K.exteriorSlice r := by
  let φ := fun p ↦ reciprocalTest (b^2) d⁻¹ d (‖p-z‖^2)
  have hφ : ContDiff ℝ 1 φ :=
    (reciprocalTest_smooth (sq_pos_of_pos hb) hd).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  filter_upwards [shifted_simultaneous_flux K hφ z] with r hr
  intro A Z ha hz hdj he hzy hi
  obtain ⟨U,_,hA,hZ,hflux⟩ := hr A Z ha hz hdj he
  have hU : U =ᵐ[K.exteriorSlice r] A := by
    filter_upwards [exterior_radial_ae K r] with x hx
    have h : x ∈ S.position ⁻¹' Metric.closedBall y r :=
      Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le hx.le)
    rw [he] at h
    exact ⟨fun hx ↦ h.resolve_right (disjoint_left.mp hZ hx),fun hx ↦ hA hx⟩
  rw [hflux,setIntegral_congr_set hU]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [ae_restrict_of_ae (exterior_radial_ae K r)] with x hx
  apply exteriorPair_bound K hb hd
  exact fun he ↦ (Metric.mem_ball.mp hzy).ne (by rw [← he,dist_eq_norm,hx])

end ProperImmersedSurfaceSlice
end LeanGeometry.Ilmanen1995
