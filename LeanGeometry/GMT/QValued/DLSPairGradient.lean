module

public import LeanGeometry.GMT.QValued.DLSExtrinsic
public import Mathlib.Analysis.Normed.Lp.ProdLp
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction
import LeanGeometry.GMT.QValued.DLSDenseGradient

/-! # A product rule for two maps with metric Sobolev bounds

DLS, Proposition 3.6. Two distance probes form a planar vector. Its norm
is the product distance for the ℓ² metric. The vector chain inequality
therefore yields the sharp directional bound for the product.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Set Metric Bornology
open scoped NNReal ENNReal
attribute [local instance] matchingMetric
variable {m K L Q : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {E : Type*} [NormedAddCommGroup E]
  {f : Source m → Sym E Q} {g : Source m → Sym E K} {h : Source m → Sym E L}
  {b c : Fin m → Source m → ℝ}
local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- Two scalar coordinates with the Euclidean norm. -/
def dlsPair (s t : ℝ) : Source 2 := WithLp.toLp 2 ![s,t]

theorem dlsPair_norm (s t : ℝ) : ‖dlsPair s t‖ = Real.sqrt (s^2 + t^2) := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [dlsPair]

theorem dlsPair_dist (s t u v : ℝ) :
    dist (dlsPair s t) (dlsPair u v) = Real.sqrt (dist s u ^ 2 + dist t v ^ 2) := by
  rw [PiLp.dist_eq_of_L2,Fin.sum_univ_two]
  rfl

/-- Formula for the ℓ² product distance without assuming any linear
structure on the factors. -/
theorem dls_product_dist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (x y : WithLp 2 (X × Y)) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num),Real.sqrt_eq_rpow]
  norm_num

theorem dls_pair_gradient (hp : 1 ≤ p)
    {u v : Source m → ℝ} {G H : Fin m → Source m → ℝ} (hu : MemLp u p μ) (hv : MemLp v p μ)
    (hg : ∀ j, MemLp (G j) p μ ∧ IsWeakPartial Ω u (G j) j)
    (hh : ∀ j, MemLp (H j) p μ ∧ IsWeakPartial Ω v (H j) j) :
    DLSVectorGradient Ω p (fun x => dlsPair (u x) (v x))
      (fun j x => dlsPair (G j x) (H j x)) := by
  apply dls_vectorGradient_of_coordinates hp
  rw [Fin.forall_fin_two]
  exact ⟨⟨hu,hg⟩,⟨hv,hh⟩⟩

theorem dls_pair_bound_memLp {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u v : X → ℝ} (hu : MemLp u p ν) (hv : MemLp v p ν) :
    MemLp (fun x => Real.sqrt (u x ^ 2 + v x ^ 2)) p ν := by
  have hp : MemLp (fun x => dlsPair (u x) (v x)) p ν := by
    apply MemLp.of_eval_piLp
    rw [Fin.forall_fin_two]
    exact ⟨hu,hv⟩
  simpa only [dlsPair_norm] using hp.norm

/-- Sharp bound for a single distance probe on the ℓ² product. -/
theorem dls_product_distance_bound (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hg : IsSobolevBound Ω p g b) (hh : IsSobolevBound Ω p h c)
    (T : WithLp 2 (Sym E K × Sym E L)) :
    DLSScalarBound Ω p (fun x => dist (WithLp.toLp 2 (g x,h x)) T)
      (fun j x => Real.sqrt ((b j x)^2 + (c j x)^2)) := by
  obtain ⟨hu,hu'⟩ := hg.2 T.fst
  obtain ⟨hv,hv'⟩ := hh.2 T.snd
  choose G hG hd he using hu'
  choose H hH hd' he' using hv'
  have hw := dls_pair_gradient (Ω := Ω) hp hu hv (fun j => ⟨hG j,hd j⟩)
    (fun j => ⟨hH j,hd' j⟩)
  have H₁ := hw.dist hb hp 0
  simp only [dist_zero_right,dlsPair_norm] at H₁
  simp only [dls_product_dist]
  refine ⟨H₁.1,fun j => ?_⟩
  obtain ⟨w,hw',hdw,hle⟩ := H₁.2 j
  refine ⟨w,hw',hdw,?_⟩
  filter_upwards [hle,he j,he' j] with x hx h₁ h₂
  refine hx.trans (Real.sqrt_le_sqrt (add_le_add ?_ ?_))
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2

end LeanGeometry.QValued
