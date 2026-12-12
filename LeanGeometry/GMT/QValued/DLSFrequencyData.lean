module

public import LeanGeometry.GMT.QValued.DLSBallGrowth
public import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # DLS Definition 3.13 and formula (3.45)

The ball energy uses the unique intrinsic energy on the ball. The
height uses the pointwise representative, which is taken continuous
in the frequency estimates. The frequency is used on positive height.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

/-- DLS (3.40), Dirichlet energy D. -/
@[expose] def dlsBallEnergy (f : Source m → Sym (Source n) Q) (x : Source m) (r : ℝ) : ℝ :=
  sInf {d : ℝ | HasDirichletEnergy (ball x r) f d}

/-- DLS (3.40), height H. -/
@[expose] def dlsHeight (f : Source m → Sym (Source n) Q) (x : Source m) (r : ℝ) : ℝ :=
  dlsSurfaceIntegral x r (fun y => matchingDist (f y) (Sym.replicate Q 0) ^ 2)

/-- DLS (3.40), Almgren frequency I on the positive-height locus.
Lean's total division gives the auxiliary value zero at zero height. -/
@[expose] def dlsFrequency (f : Source m → Sym (Source n) Q) (x : Source m) (r : ℝ) : ℝ :=
  r * dlsBallEnergy f x r / dlsHeight f x r

theorem HasDirichletEnergy.dlsBallEnergy_eq {D : ℝ}
    (h : HasDirichletEnergy (ball x r) f D) : dlsBallEnergy f x r = D := by
  have heq : {d : ℝ | HasDirichletEnergy (ball x r) f d} = {D} :=
    Set.ext fun d => ⟨fun hd => HasDirichletEnergy.unique hd h,
      fun hd => (mem_singleton_iff.mp hd).symm ▸ h⟩
  rw [dlsBallEnergy,heq,csInf_singleton]

theorem MemMetricSobolev.hasBallEnergy (hf : MemMetricSobolev (ball x r) 2 f) :
    HasDirichletEnergy (ball x r) f (dlsBallEnergy f x r) := by
  obtain ⟨D,hD,_⟩ := hf.existsUnique_dirichletEnergy isOpen_ball isBounded_ball
  rwa [hD.dlsBallEnergy_eq]

theorem IsDirMinimizing.sobolev (hf : IsDirMinimizing Ω f) :
    MemMetricSobolev Ω 2 f := by
  obtain ⟨_,h,_⟩ := hf
  exact h.1

theorem dls_ball_energy_eq (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hx : ball x r ⊆ (Ω : Set X)) :
    dlsBallEnergy f x r = ∫ y in ball x r, dlsSheetEnergy (L y) :=
  (dls_dirichlet_of_approx (Ω := ⟨ball x r,isOpen_ball⟩) isBounded_ball (hf.mono hx)
    (ae_restrict_of_ae_restrict_of_subset hx hd)).2.dlsBallEnergy_eq

theorem dls_height_nonneg (f : Source m → Sym (Source n) Q) (x : Source m) (hr : 0 ≤ r) :
    0 ≤ dlsHeight f x r :=
  mul_nonneg (pow_nonneg hr _) (integral_nonneg fun _ => sq_nonneg _)

theorem dls_frequency_nonneg (hf : MemMetricSobolev (ball x r) 2 f) (hr : 0 ≤ r) :
    0 ≤ dlsFrequency f x r :=
  div_nonneg (mul_nonneg hr hf.hasBallEnergy.nonneg) (dls_height_nonneg _ _ hr)

/-- The energy is absolutely continuous up to both endpoints. Formula
(3.45) holds with any almost-everywhere labeling of the derivative. -/
theorem dls_ball_energy_ac [NeZero m] (hf : MemMetricSobolev Ω 2 f)
    (hd : ∀ᵐ y ∂μΩ, HasApproxQFDerivAt f (a y) (L y) y)
    (hR : 0 ≤ R) (hx : ball x R ⊆ (Ω : Set X)) :
    AbsolutelyContinuousOnInterval (dlsBallEnergy f x) 0 R ∧
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasDerivAt (dlsBallEnergy f x)
      (dlsSurfaceIntegral x r (fun y => dlsSheetEnergy (L y))) r := by
  have hi : IntegrableOn (fun y => dlsSheetEnergy (L y)) (ball x R) :=
    (dls_dirichlet_of_approx (Ω := ⟨ball x R,isOpen_ball⟩) isBounded_ball (hf.mono hx)
      (ae_restrict_of_ae_restrict_of_subset hx hd)).1
  have he (t : ℝ) (ht : t ≤ R) := dls_ball_energy_eq hf hd ((ball_subset_ball ht).trans hx)
  obtain ⟨hac,hder⟩ := dls_ball_integral_ac hR hi
  constructor
  · apply hac.congr
    rw [uIcc_of_le hR]
    exact fun t ht => (he t ht.2).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,hder] with t ht hd'
    apply hd'.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht.2] with u hu
    exact he u (le_of_lt hu)

end LeanGeometry.QValued
