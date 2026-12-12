module

public import LeanGeometry.GMT.QValued.DLSHomogeneityScalar
import LeanGeometry.GMT.QValued.DLSWhiteEmbedding

/-! # From constant Almgren frequency to exact homogeneity -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "B" => ball x R
local notation "μB" => volume.restrict B

private theorem homogeneous_of_inverse_law
    (h : ∀ y ∈ B, ∀ t : ℝ, 1 ≤ t →
      dilate (t ^ α) (f (x + t⁻¹ • (y-x))) = f y) : IsDLSHomogeneous f x R α := by
  intro y hy t ht hy'
  rcases le_total 1 t with h' | h'
  · simpa only [add_sub_cancel_left,inv_smul_smul₀ ht.ne',add_sub_cancel] using
      (h _ hy' t h').symm
  have hh := congrArg (dilate (t ^ α)) (h y hy t⁻¹ (one_le_inv₀ ht |>.mpr h'))
  rwa [inv_inv,Real.inv_rpow ht.le,dilate_mul,mul_inv_cancel₀
    (Real.rpow_pos_of_pos ht _).ne',dilate_one] at hh

/-- A continuous Sobolev map satisfying the Euler equation on each sheet
is homogeneous. White's conic embedding reduces this to finitely many
one-homogeneous real tests and the scalar weak Euler equation. -/
theorem dls_homogeneous_of_euler (hf : MemMetricSobolev B 2 f)
    (hcont : ContinuousOn f B)
    (he : ∀ᵐ y ∂μB, ∀ b M, HasApproxQFDerivAt f b M y →
      ∀ i, M i (y-x) = α • b i) : IsDLSHomogeneous f x R α := by
  by_cases h : Q ≠ 0 ∧ n ≠ 0
  · let : NeZero Q := ⟨h.1⟩
    let : NeZero n := ⟨h.2⟩
    obtain ⟨N,_,_,ξ,hi,hξ,_,_,hc⟩ := white_bilipschitz_embedding_conic Q n
    let U : Opens X := ⟨B,isOpen_ball⟩
    let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    apply homogeneous_of_inverse_law
    intro y hy t ht
    apply hi
    rw [hc _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) α).le]
    ext i
    let φ (P : Sym (Source n) Q) := ξ P i
    have hl : LipschitzWith 1 φ := by
      apply LipschitzWith.of_dist_le_mul
      intro P Z
      apply le_trans _ (hξ.dist_le_mul P Z)
      rw [dist_eq_norm,dist_eq_norm]
      exact PiLp.norm_apply_le (ξ P - ξ Z) i
    have hd (s : ℝ) (hs : 0 ≤ s) (P) : φ (dilate s P) = s * φ P := by
      unfold φ
      rw [hc s hs]
      rfl
    obtain ⟨hu,G,hG,hD,he'⟩ := dls_weak_euler_coordinate (Ω := U)
      isBounded_ball hf he hl hd
    exact dls_euler_scalar (hu.integrable (by norm_num)) (hl.continuous.comp_continuousOn hcont)
      (α := α) (fun _ => dls_euler_weak_test (Ω := U) isBounded_ball hu hG hD he') ht hy
  intro y _ t _ _
  apply Subtype.ext
  rw [← ofFn_sheets (f _),← ofFn_sheets (dilate _ _)]
  congr 2
  funext i
  have hn := not_not.mp (fun (hn : n ≠ 0) => h ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne',hn⟩)
  subst n
  exact Subsingleton.elim _ _

/-- Forward direction of DLS Corollary 3.16 on an arbitrary interior ball. -/
theorem dls_homogeneous_of_frequency [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hR : 0 < R) (hx : B ⊆ (Ω : Set X))
    (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (hi : ∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) : IsDLSHomogeneous f x R α :=
  dls_homogeneous_of_euler (hmin.sobolev.mono hx) (hcont.mono hx)
    (dls_radial_euler_of_frequency hb hmin hcont hR hx hp hi)

end LeanGeometry.QValued
