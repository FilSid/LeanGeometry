module

public import LeanGeometry.GMT.QValued.DLSSliceScalar
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dense distance probes on the sphere

The bound on the tangential weak derivative is closed under pointwise
limits with an integrable majorant. This lets us use a common set of
radii for a countable dense family in the target.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)
attribute [local instance] matchingMetric

variable {p : ℝ≥0∞}

private theorem sphere_probe_limit {b : S → ℝ} {u : ℕ → S → ℝ} {v C : S → ℝ}
    {j : Fin m} (hp : 1 ≤ p) (hb : MemLp b p σ)
    (hd : ∀ n, ∃ g : S → ℝ, MemLp g p σ ∧ IsWeakSpherePartial (u n) g j ∧
      ∀ᵐ θ ∂σ, |g θ| ≤ b θ)
    (hu : ∀ n, MemLp (u n) p σ) (hC : Integrable C σ)
    (hbound : ∀ n θ, |u n θ| ≤ C θ)
    (hlim : ∀ θ, Tendsto (fun n => u n θ) atTop (𝓝 (v θ))) :
    ∃ g : S → ℝ, MemLp g p σ ∧ IsWeakSpherePartial v g j ∧
      ∀ᵐ θ ∂σ, |g θ| ≤ b θ := by
  choose g hg hw hgb using hd
  obtain ⟨τ,h,hτ,hh,hhb,ht⟩ := dls_dominated_subseq hp hb hg hgb
  refine ⟨h,hh,?_,hhb⟩
  intro φ hφ
  let a := fun θ : S => φ θ.val
  have ha : Continuous a := hφ.continuous.comp continuous_subtype_val
  have hm : MemLp a ∞ σ := ha.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) _
  apply tendsto_nhds_unique (ht a hm)
  let ψ := fun θ : S => ((m:ℝ)-1)*θ.val j*φ θ.val -
    fderiv ℝ φ θ.val (dlsSphereVector j θ)
  have hψ : Continuous ψ := dls_sphere_test_continuous j hφ
  have hconv : Tendsto (fun k => ∫ θ, u (τ k) θ * ψ θ ∂σ) atTop
      (𝓝 (∫ θ, v θ * ψ θ ∂σ)) := by
    apply tendsto_integral_of_dominated_convergence (fun θ => C θ * |ψ θ|)
    · exact fun k => (hu (τ k)).aestronglyMeasurable.mul hψ.aestronglyMeasurable
    · exact dls_sphere_integrable_mul hC hψ.abs
    · intro k
      filter_upwards with θ
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ _) (abs_nonneg _)
    · exact Eventually.of_forall fun θ => ((hlim θ).comp hτ.tendsto_atTop).mul_const _
  exact hconv.congr' (Eventually.of_forall fun k => (hw (τ k) φ hφ).symm)

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E] {f : (sphere (0:Source m) 1 : Type) → Sym E Q}
  {b : Fin m → (sphere (0:Source m) 1 : Type) → ℝ} {T : ℕ → Sym E Q}

/-- The same sphere majorants apply to all distance probes when they
apply to a single dense family. -/
theorem dls_sphere_bound_iff_dense (hp : 1 ≤ p) (hT : DenseRange T) :
    IsSphereSobolevBound p f b ↔
      (∀ j, MemLp (b j) p σ ∧ 0 ≤ᵐ[σ] b j) ∧
      ∀ k, MemLp (fun θ => matchingDist (f θ) (T k)) p σ ∧
        ∀ j, ∃ g : S → ℝ, MemLp g p σ ∧
          IsWeakSpherePartial (fun θ => matchingDist (f θ) (T k)) g j ∧
          ∀ᵐ θ ∂σ, |g θ| ≤ b j θ := by
  refine ⟨fun hb => ⟨hb.1,fun k => hb.2 (T k)⟩,?_⟩
  rintro ⟨hb,ht⟩
  refine ⟨hb,fun P => ?_⟩
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp (hT P)
  choose k hk using hs
  have hs' : Tendsto (fun i => T (k i)) atTop (𝓝 P) :=
    hlim.congr' (Eventually.of_forall fun i => (hk i).symm)
  obtain ⟨C,hC⟩ := (tendsto_const_nhds.dist hs' (a := T 0)).bddAbove_range
  let u (i : ℕ) (θ : S) := matchingDist (f θ) (T (k i))
  let v (θ : S) := matchingDist (f θ) P
  let B (θ : S) := matchingDist (f θ) (T 0) + C
  have hB : MemLp B p σ := (ht 0).1.add (memLp_const C)
  have hu (i : ℕ) : MemLp (u i) p σ := (ht (k i)).1
  have hub (i : ℕ) (θ : S) : |u i θ| ≤ B θ := by
    have hnn : 0 ≤ u i θ := dist_nonneg (x := f θ) (y := T (k i))
    rw [abs_of_nonneg hnn]
    exact (matchingDist_triangle (f θ) (T 0) (T (k i))).trans
      (add_le_add le_rfl (hC (mem_range_self i)))
  have huv (θ : S) : Tendsto (fun i => u i θ) atTop (𝓝 (v θ)) :=
    (tendsto_const_nhds (x := f θ)).dist hs'
  refine ⟨hB.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hu i).aestronglyMeasurable) (Eventually.of_forall huv)) ?_,fun j => ?_⟩
  · filter_upwards with θ
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' (huv θ).abs (fun i => hub i θ)
  · exact sphere_probe_limit hp (hb j).1 (fun i => (ht (k i)).2 j) hu
      (hB.integrable hp) hub huv

end LeanGeometry.QValued
