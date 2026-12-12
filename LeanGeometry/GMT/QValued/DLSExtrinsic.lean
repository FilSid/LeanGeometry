module

public import LeanGeometry.GMT.QValued.DLSVectorGradient
public import LeanGeometry.GMT.QValued.IntrinsicEnergy
import LeanGeometry.GMT.QValued.DLSEmbedding
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction

/-! # Equivalence of the intrinsic and extrinsic Sobolev theories

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Theorem 2.4, p. 23. Euclidean derivatives are vector weak derivatives.
Taking countably many linear tests avoids a dimension factor in the
forward bound. The inverse estimate extends each probe from the image by
the scalar Lipschitz extension theorem.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter TauCeti Set Bornology Metric
open scoped NNReal ENNReal RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n N Q : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}
  {ξ : Sym E Q → Source N} {G : Fin m → Source m → Source N} {C : ℝ≥0}
local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- A nonexpanding Euclidean realization of a Sobolev map has a
classical vector-valued weak gradient. -/
theorem IsSobolevBound.vectorGradient (hf : IsSobolevBound Ω p f b)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) (hξ : LipschitzWith 1 ξ) :
    ∃ G, DLSVectorGradient Ω p (ξ ∘ f) G := by
  have hi (i : Fin N) : LipschitzWith 1 (fun x => ξ x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply le_trans _ (hξ.dist_le_mul x y)
    rw [dist_eq_norm,dist_eq_norm]
    exact PiLp.norm_apply_le (ξ x - ξ y) i
  have h (i : Fin N) := hf.lipschitz_test hp hb (hi i)
  choose g hg hd _ using fun i => (h i).2
  exact ⟨fun j x => WithLp.toLp 2 (fun i => g i j x),dls_vectorGradient_of_coordinates hp
    (fun i => ⟨(h i).1,fun j => ⟨hg i j,hd i j⟩⟩)⟩

/-- Sharp forward bound in Theorem 2.4, separately in each direction. -/
theorem IsSobolevBound.vectorGradient_le (hf : IsSobolevBound Ω p f b)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) (hξ : LipschitzWith 1 ξ)
    (hG : DLSVectorGradient Ω p (ξ ∘ f) G) (j : Fin m) :
    ∀ᵐ x ∂μ, ‖G j x‖ ≤ b j x := by
  let B := closedBall (0 : Source N) 1
  let : Nonempty B := ⟨⟨0,by simp [B]⟩⟩
  let T := denseSeq B
  have hT : DenseRange T := denseRange_denseSeq _
  have hdir (i : ℕ) : ∀ᵐ x ∂μ, ⟪(T i : Source N),G j x⟫ ≤ b j x := by
    let a : Source N := T i
    have ha : ‖a‖ ≤ 1 := by
      simpa only [B,mem_closedBall,dist_zero_right] using (T i).property
    let L := innerSL ℝ a
    have hl : LipschitzWith 1 (fun y => L (ξ y)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      refine le_trans ?_ (hξ.dist_le_mul x y)
      rw [dist_eq_norm,← map_sub,dist_eq_norm]
      exact (norm_inner_le_norm a _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    have ht := hf.lipschitz_test hp hb hl
    obtain ⟨g,hg,hd,he⟩ := ht.2 j
    have hder := ((hG.2 j).2.clm_comp L).ae_eq (hd.line hp ht.1 hg)
    filter_upwards [he,hder] with x hx hdx
    change L (G j x) = g x at hdx
    change L (G j x) ≤ _
    exact (le_abs_self _).trans (by simpa only [NNReal.coe_one,one_mul,← hdx] using hx)
  filter_upwards [ae_all_iff.mpr hdir] with x hx
  obtain ⟨a,ha⟩ := dls_norm_witness (G j x)
  rw [← ha]
  exact hT.induction_on (p := fun t => ⟪(t : Source N),G j x⟫ ≤ b j x) a
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const) hx

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Transfer a distance probe to a subset on which the inverse has
a controlled Lipschitz constant. This also applies to local isometries. -/
theorem dls_factor_distance {s : Set (Sym E Q)} (hi : Function.Injective ξ)
    (hinv : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ C * dist (ξ a) (ξ b)) (T : Sym E Q) :
    ∃ φ : Source N → ℝ, LipschitzWith C φ ∧ ∀ a ∈ s, φ (ξ a) = matchingDist a T := by
  let : Nonempty (Sym E Q) := ⟨T⟩
  let L := Function.invFun ξ
  have hL : Function.LeftInverse L ξ := Function.leftInverse_invFun hi
  have h : LipschitzOnWith C (fun x => dist (L x) T) (ξ '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [hL,hL]
    exact (dist_dist_dist_le_left _ _ _).trans (hinv _ ha _ hb)
  obtain ⟨φ,hφ,he⟩ := h.extend_real
  refine ⟨φ,hφ,fun a ha => ?_⟩
  exact (he (mem_image_of_mem ξ ha)).symm.trans (congrArg (fun t => dist t T) (hL a))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Pull back all distance coordinates through a Lipschitz inverse. -/
theorem DLSVectorGradient.sobolevBound (hG : DLSVectorGradient Ω p (ξ ∘ f) G)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hinv : ∀ a b, Dist.dist a b ≤ C * Dist.dist (ξ a) (ξ b)) :
    IsSobolevBound Ω p f (fun j x => C * ‖G j x‖) := by
  have hi : Function.Injective ξ := fun a b h => dist_le_zero.mp (by simpa [h] using hinv a b)
  refine ⟨fun j => ⟨(hG.2 j).1.norm.const_mul _,Eventually.of_forall fun x =>
    mul_nonneg C.coe_nonneg (norm_nonneg _)⟩,fun T => ?_⟩
  obtain ⟨φ,hφ,he⟩ := dls_factor_distance (s := univ) (C := C) hi
    (fun a _ b _ => hinv a b) T
  have ht : DLSScalarBound Ω p (fun x => matchingDist (f x) T)
      (fun j x => C * ‖G j x‖) := by
    simpa only [Function.comp_apply,he _ (mem_univ _)] using hG.lipschitz_test hb hp hφ
  exact ht


/-- The norm in the energy density, in the convention of Definition 0.6. -/
@[expose] def dlsGradientSize (b : Fin m → Source m → ℝ) (x : Source m) : ℝ :=
  Real.sqrt (∑ j, b j x ^ 2)

theorem dlsGradientSize_le_mul {u v : Fin m → Source m → ℝ} {x : Source m}
    {K : ℝ} (hK : 0 ≤ K) (hn : ∀ j, 0 ≤ u j x)
    (hle : ∀ j, u j x ≤ K * v j x) :
    dlsGradientSize u x ≤ K * dlsGradientSize v x := by
  unfold dlsGradientSize
  rw [← Real.sqrt_sq hK,← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hn j) (hle j) _

local instance extrinsicMatchingBorel (Q : ℕ) (F : Type*) [NormedAddCommGroup F] :
    MeasurableSpace (Sym F Q) := borel _

/-- Intrinsic/extrinsic Sobolev equivalence for any embedding as in Theorem 2.1. -/
theorem dls_sobolev_iff_vectorGradient (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hξ : LipschitzWith 1 ξ) (hinv : ∀ a b, dist a b ≤ C * dist (ξ a) (ξ b)) :
    MemMetricSobolev Ω p f ↔ ∃ G, DLSVectorGradient Ω p (ξ ∘ f) G := by
  constructor
  · rintro ⟨_,_,b,hbnd⟩
    exact hbnd.vectorGradient hb hp hξ
  · rintro ⟨G,hG⟩
    have ht := hG.sobolevBound hb hp hinv
    let : ProperSpace (Sym E Q) := matching_properSpace
    let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
    let : BorelSpace (Sym E Q) := ⟨rfl⟩
    exact ⟨hp,dls_aemeasurable_of_dense_probes (denseSeq (Sym E Q)) (denseRange_denseSeq _)
      f (fun i => (ht.2 _).1.aemeasurable),_,ht⟩

/-- Pointwise gradient inequalities, for any representatives of the
least intrinsic partials and the classical vector derivative. -/
theorem dls_extrinsic_gradient_bounds (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hξ : LipschitzWith 1 ξ) (hinv : ∀ a b, dist a b ≤ C * dist (ξ a) (ξ b))
    (hf : IsLeastSobolevBound Ω p f b) (hG : DLSVectorGradient Ω p (ξ ∘ f) G) :
    ∀ᵐ x ∂μ, dlsGradientSize (fun j y => ‖G j y‖) x ≤ dlsGradientSize b x ∧
      dlsGradientSize b x ≤ C * dlsGradientSize (fun j y => ‖G j y‖) x := by
  have h₁ := hf.1.vectorGradient_le hb hp hξ hG
  have h₂ := hf.2 _ (hG.sobolevBound hb hp hinv)
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr h₂] with x hx hy
  constructor
  · exact (dlsGradientSize_le_mul (v := b) (K := 1) (x := x)
      (u := fun j y => ‖G j y‖) zero_le_one (fun j => norm_nonneg (G j x))
      (fun j => (hx j).trans_eq (one_mul _).symm)).trans_eq (one_mul _)
  · exact dlsGradientSize_le_mul (u := b) (v := fun j y => ‖G j y‖) (x := x) C.coe_nonneg
      (fun j => (norm_nonneg _).trans (hx j)) hy

/-- **DLS Theorem 2.4**. The embedding and the inverse constant depend
only on Q and the target dimension. They work simultaneously for every
source dimension, bounded open domain, exponent and map. -/
theorem dls_theorem_2_4 (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ≥0) (ξ : Sym (Source n) Q → Source N),
      0 < C ∧ Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ a b, dist a b ≤ C * dist (ξ a) (ξ b)) ∧
      ∀ (m : ℕ) (Ω : Opens (Source m)), IsBounded (Ω : Set (Source m)) →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : Source m → Sym (Source n) Q,
        (MemMetricSobolev Ω p f ↔ ∃ G, DLSVectorGradient Ω p (ξ ∘ f) G) ∧
        (MemMetricSobolev Ω p f →
          ∃ b G, IsLeastSobolevBound Ω p f b ∧ DLSVectorGradient Ω p (ξ ∘ f) G ∧
            ∀ᵐ x ∂volume.restrict (Ω : Set (Source m)),
              dlsGradientSize (fun j y => ‖G j y‖) x ≤ dlsGradientSize b x ∧
              dlsGradientSize b x ≤ C * dlsGradientSize (fun j y => ‖G j y‖) x) := by
  obtain ⟨N,C,hC,ξ,hi,hξ,hinv⟩ := almgren_bilipschitz_embedding Q n
  let K : ℝ≥0 := ⟨C,hC.le⟩
  refine ⟨N,K,ξ,hC,hi,hξ,hinv,?_⟩
  intro m Ω hb p hp f
  have he := dls_sobolev_iff_vectorGradient (f := f) (C := K) hb hp hξ hinv
  refine ⟨he,fun hf => ?_⟩
  obtain ⟨b,hbnd⟩ := hf.exists_least_bound Ω.isOpen hb
  obtain ⟨G,hG⟩ := he.mp hf
  exact ⟨b,G,hbnd,hG,dls_extrinsic_gradient_bounds (C := K) hb hp hξ hinv hbnd hG⟩

end LeanGeometry.QValued
