module

public import LeanGeometry.Ilmanen1995.IntegralFlatTangent
public import LeanGeometry.Ilmanen1995.RectifiableLowDefectLimit
import Mathlib.Tactic.Positivity

/-! # Integrality for the rectifiable limit at scale one -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => ℝ × ℝ

variable [MeasurableSpace E] [BorelSpace E]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M]

/-- The real graph gives the existing integral-varifold representation
as soon as its actual density is integer on the carrier. -/
public theorem HasSurfaceTangentGraph.isIntegralSurfaceVarifold
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (hi : ∀ x ∈ A, ∃ n : ℕ, θ x = n) : IsIntegralSurfaceVarifold W := by
  obtain ⟨hreg,hA,hθ,hτ,hsub,_,hrect,_,_,hf,hd,_,ha,_,hW⟩ := hg
  let n (x : E) := ⌊θ x⌋₊
  have he (x : E) (hx : x ∈ A) : θ x = (n x : ℝ) := by
    obtain ⟨m,hm⟩ := hi x hx
    simp only [n,hm,Nat.floor_natCast]
  have hn : Measurable n := Nat.floor_mono.measurable.comp hθ
  refine ⟨hreg,A,n,τ,hA,hrect,(measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hn,hτ,hf,?_,?_⟩
  · filter_upwards [ha] with y hy
    have hp := (hd y.val).2.1.mpr (hsub y.property)
    rw [he y.val y.property] at hp
    exact ⟨Nat.cast_pos.mp hp,hy.1⟩
  · have heq : ((μHE[2] : Measure E).restrict A).withDensity (fun x ↦ ENNReal.ofReal (θ x)) =
        ((μHE[2] : Measure E).restrict A).withDensity (fun x ↦ (n x : ℝ≥0∞)) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [he x hx,ENNReal.ofReal_natCast]
    rw [heq] at hW
    exact hW

/-- The *same* density and tangent graph obtained from the unit defect have
positive integer density on their carrier, with the joint measure integral.
No hypothesis is made on individual atoms of the limiting curvature measure. -/
public theorem HasSurfaceTangentGraph.integral_of_vague_curvature
    {W : Measure (SurfaceVarifoldPoint E)} {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ)
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (h3 : ∀ i j, ContDiffOn ℝ 3 ((S i).position ∘ (S i).inverse j) ((S i).charts j).target)
    {Λ : Measure E} (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ) :
    (∀ x ∈ A, ∃ n : ℕ, 0 < n ∧ θ x = n) ∧ IsIntegralSurfaceVarifold W := by
  have hi (x : E) (hx : x ∈ A) : ∃ n : ℕ, 0 < n ∧ θ x = n := by
    obtain ⟨_,_,_,_,hsub,_,_,_,_,_,hd,ht,_⟩ := hg
    have hp := (hd x).2.1.mpr (hsub hx)
    let y : A := ⟨x,hx⟩
    obtain ⟨n,hn⟩ := exists_nat_of_flat_tangent_of_vague_curvature S h3 hV hΛ x
      (τ y) hp.le (tendsto_id (x := 𝓝[>] (0:ℝ))) (ht y).2.2
    exact ⟨n,Nat.cast_pos.mp (hp.trans_eq hn),hn⟩
  exact ⟨hi,hg.isIntegralSurfaceVarifold fun x hx ↦ (hi x hx).imp fun _ h ↦ h.2⟩

end LeanGeometry.Ilmanen1995
