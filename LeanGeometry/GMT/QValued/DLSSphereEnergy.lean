module

public import LeanGeometry.GMT.QValued.DLSSphereSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Existence and uniqueness of the tangential Dirichlet energy
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

/-- The distributional derivative is unique, by testing against compactly supported
ambient smooth functions for the pushforward of the spherical measure. -/
theorem IsWeakSpherePartial.ae_eq {u g h : S → ℝ} {j : Fin m}
    (hg : IsWeakSpherePartial u g j) (hh : IsWeakSpherePartial u h j)
    (hgi : Integrable g σ) (hhi : Integrable h σ) :
    g =ᵐ[σ] h := by
  classical
  let ext (a : S → ℝ) (x : X) : ℝ := if hx : x ∈ sphere (0 : X) 1 then a ⟨x,hx⟩ else 0
  have he (a : S → ℝ) (θ : S) : ext a θ.val = a θ := by simp [ext]
  have hv : MeasurableEmbedding (Subtype.val : S → X) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hi (a : S → ℝ) (ha : Integrable a σ) :
      LocallyIntegrable (ext a) ((σ).map Subtype.val) := by
    apply Integrable.locallyIntegrable
    rw [hv.integrable_map_iff]
    exact ha.congr (.of_forall fun θ => (he a θ).symm)
  have htest : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x • ext g x ∂(σ).map Subtype.val) =
      ∫ x, φ x • ext h x ∂(σ).map Subtype.val := by
    intro φ hφ _
    rw [hv.integral_map, hv.integral_map]
    simpa only [he,smul_eq_mul,mul_comm] using (hg φ hφ).trans (hh φ hφ).symm
  simpa only [EventuallyEq,he] using hv.ae_map_iff.mp
    (ae_eq_of_integral_contDiff_smul_eq (hi g hgi) (hi h hhi) htest)

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Every Sobolev map on a sphere has least tangential derivative bounds. -/
theorem MemSphereSobolev.exists_least_bound {p : ℝ≥0∞} {u : S → Sym E Q}
    (hu : MemSphereSobolev p u) :
    ∃ b, IsLeastSphereSobolevBound p u b := by
  obtain ⟨hp, _, b₀, hb₀⟩ := hu
  choose g hg using fun (j : Fin m) (T : Sym E Q) => (hb₀.2 T).2 j
  let F (j : Fin m) (T : Sym E Q) (x : S) := |g j T x|
  have hmaj (c : Fin m → S → ℝ) (hc : IsSphereSobolevBound p u c) (j : Fin m) :
      Majorant σ p (F j) (c j) := by
    refine ⟨(hc.1 j).1, (hc.1 j).2, fun T => ?_⟩
    obtain ⟨w, hw, hw', hle⟩ := (hc.2 T).2 j
    have he := (hg j T).2.1.ae_eq hw' ((hg j T).1.integrable hp) (hw.integrable hp)
    filter_upwards [he, hle] with x hx hy
    simpa only [F, hx] using hy
  choose b hb hleast using fun j => exists_least_majorant hp ⟨b₀ j, hmaj b₀ hb₀ j⟩
  refine ⟨b, ⟨fun j => ⟨(hb j).1, (hb j).2.1⟩, fun T => ?_⟩,
    fun c hc j => hleast j _ (hmaj c hc j)⟩
  exact ⟨(hb₀.2 T).1, fun j => ⟨g j T, (hg j T).1, (hg j T).2.1, (hb j).2.2 T⟩⟩

/-- Existence and uniqueness, including the scaling to radius R. -/
theorem MemSphereSobolev.existsUnique_sphereEnergy {u : S → Sym E Q}
    (hu : MemSphereSobolev 2 u) (R : ℝ) : ∃! D, HasSphereDirichletEnergy R u D := by
  obtain ⟨b,hb⟩ := hu.exists_least_bound
  refine ⟨_,⟨hu,b,hb,rfl⟩,?_⟩
  rintro _ ⟨_,c,hc,rfl⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (hc.2 b hb.1), ae_all_iff.mpr (hb.2 c hc.1)] with θ h₁ h₂
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t^2) (le_antisymm (h₁ j) (h₂ j)))

/-- An arbitrary tangential upper bound gives an upper bound on energy. -/
theorem HasSphereDirichletEnergy.le_of_bound {u : S → Sym E Q} {R D : ℝ}
    (hD : HasSphereDirichletEnergy R u D) (hR : 0 ≤ R)
    {b : Fin m → S → ℝ} (hb : IsSphereSobolevBound 2 u b) :
    D ≤ R^(m-1) / R^2 * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ := by
  obtain ⟨_,c,hc,rfl⟩ := hD
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ => (hc.1.1 j).1.integrable_sq))
    (integrable_finsetSum _ (fun j _ => (hb.1 j).1.integrable_sq))
  filter_upwards [ae_all_iff.mpr (hc.2 b hb),
    ae_all_iff.mpr (fun j => (hc.1.1 j).2)] with θ hle hpos
  exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (hpos j) (hle j) _)

end LeanGeometry.QValued
