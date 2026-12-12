module

public import LeanGeometry.GMT.QValued.DLSScalarCalculus
public import LeanGeometry.GMT.QValued.MatchingTopology
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction

/-! # Lipschitz tests for metric Sobolev maps

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Proposition 4.1, pp. 55–56. The distance-cone construction (4.1) works
for arbitrary real-valued tests. The bound on each coordinate is preserved
with the exact Lipschitz factor, even at the endpoint exponents.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set
open scoped ENNReal NNReal Topology

variable {m : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {b : Fin m → Source m → ℝ}
local notation "μ" => volume.restrict (Ω : Set (Source m))

private def firstMin (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | n + 1 => min (firstMin a n) (a (n+1))

private theorem firstMin_le (a : ℕ → ℝ) (n : ℕ) : firstMin a n ≤ a n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

private theorem firstMin_anti (a : ℕ → ℝ) : Antitone (firstMin a) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

private theorem le_firstMin {a : ℕ → ℝ} {c : ℝ} (h : ∀ i, c ≤ a i)
    (n : ℕ) : c ≤ firstMin a n := by
  induction n with
  | zero => exact h 0
  | succ n ih => exact le_min ih (h _)

/-- A common Lᵖ bound on weak derivatives passes to the pointwise
infimum of countably many functions between two integrable barriers. -/
theorem dls_scalarBound_of_inf (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hbnd : ∀ j, MemLp (b j) p μ) {a : ℕ → Source m → ℝ} {v C : Source m → ℝ}
    (ha : ∀ i, DLSScalarBound Ω p (a i) b) (hC : MemLp C p μ)
    (hl : ∀ x, -v x ≤ C x) (hu : ∀ x, a 0 x ≤ C x)
    (hmin : ∀ x, IsGLB (range fun i => a i x) (v x)) :
    DLSScalarBound Ω p v b := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let u (n : ℕ) (x : Source m) := firstMin (fun i => a i x) n
  have hn (n : ℕ) : DLSScalarBound Ω p (u n) b := by
    induction n with
    | zero => exact ha 0
    | succ n ih => exact ih.min (ha (n+1)) hp hb
  have hlb (x : Source m) (i : ℕ) : v x ≤ a i x := (hmin x).1 (mem_range_self i)
  have hlow (x : Source m) (n : ℕ) : v x ≤ u n x := le_firstMin (hlb x) n
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
    apply Eventually.of_forall
    intro x
    have hbd : BddBelow (range fun n => u n x) :=
      ⟨v x,forall_mem_range.mpr (hlow x)⟩
    have he : v x = ⨅ n, u n x := by
      apply le_antisymm (le_ciInf (hlow x))
      apply (hmin x).2
      exact forall_mem_range.mpr fun i => (ciInf_le hbd i).trans (firstMin_le _ i)
    rw [he]
    exact tendsto_atTop_ciInf (firstMin_anti _) hbd
  have hc (n : ℕ) : ∀ᵐ x ∂μ, |u n x| ≤ C x := by
    apply Eventually.of_forall
    intro x
    exact abs_le'.mpr ⟨(firstMin_anti (fun i => a i x) (Nat.zero_le n)).trans (hu x),
      (neg_le_neg (hlow x n)).trans (hl x)⟩
  constructor
  · apply hC.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hn n).1.aestronglyMeasurable) hlim)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le'.mpr ⟨(hlb x 0).trans (hu x),hl x⟩
  · intro j
    exact dls_dominated_weak_partial_of_bound hb hp (hbnd j) (fun n => (hn n).2 j)
      (fun n => (hn n).1) (hC.integrable hp) hc hlim

/-- Each Lipschitz test has the same coordinate bounds as the distances
up to the Lipschitz factor. Only distances to a dense sequence are needed. -/
theorem dls_lipschitz_of_distance_bounds (hb : IsBounded (Ω : Set (Source m)))
    (hp : 1 ≤ p) (hbnd : ∀ j, MemLp (b j) p μ)
    {Y : Type*} [MetricSpace Y] {f : Source m → Y}
    (T : ℕ → Y) (hT : DenseRange T)
    (hd : ∀ i, DLSScalarBound Ω p (fun x => dist (f x) (T i)) b)
    {K : ℝ≥0} {φ : Y → ℝ} (hφ : LipschitzWith K φ) :
    DLSScalarBound Ω p (fun x => φ (f x)) (fun j x => K * b j x) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let a (i : ℕ) (x : Source m) := φ (T i) + K * dist (f x) (T i)
  have ha (i : ℕ) : DLSScalarBound Ω p (a i) (fun j x => K * b j x) := by
    simpa only [abs_of_nonneg K.coe_nonneg] using (hd i).affine hp hb (φ (T i)) K
  let C (x : Source m) := |φ (T 0)| + K * dist (f x) (T 0)
  have hC : MemLp C p μ := (memLp_const _).add ((hd 0).1.const_mul _)
  have he (x : Source m) (y : Y) : |φ (f x) - φ y| ≤ K * dist (f x) y := by
    simpa only [Real.dist_eq] using hφ.dist_le_mul (f x) y
  refine dls_scalarBound_of_inf hb hp (fun i => (hbnd i).const_mul _) ha hC ?_ ?_ ?_
  · intro x
    dsimp only [C]
    linarith [(abs_le'.mp (he x (T 0))).2,neg_le_abs (φ (T 0))]
  · exact fun _ => add_le_add_left (le_abs_self _) _
  · intro x
    constructor
    · refine forall_mem_range.mpr fun i => ?_
      dsimp only [a]
      linarith [(abs_le'.mp (he x (T i))).1]
    · intro z hz
      have hle : z ≤ φ (f x) + K * dist (f x) (f x) :=
        hT.induction_on (p := fun y => z ≤ φ y + K * dist (f x) y) (f x)
          (isClosed_le continuous_const (hφ.continuous.add
            (continuous_const.mul (continuous_const.dist continuous_id))))
          (fun i => hz (mem_range_self i))
      simpa using hle


attribute [local instance] matchingMetric
local instance lipTestBorel (Q : ℕ) (E : Type*) [NormedAddCommGroup E] :
    MeasurableSpace (Sym E Q) := borel _

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f : Source m → Sym E Q}

/-- Coordinate version of Proposition 4.1, for any admissible family of bounds. -/
theorem IsSobolevBound.lipschitz_test (hf : IsSobolevBound Ω p f b) (hp : 1 ≤ p)
    (hb : IsBounded (Ω : Set (Source m))) {K : ℝ≥0} {φ : Sym E Q → ℝ}
    (hφ : LipschitzWith K φ) :
    DLSScalarBound Ω p (fun x => φ (f x)) (fun j x => K * b j x) := by
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  exact dls_lipschitz_of_distance_bounds hb hp (fun j => (hf.1 j).1)
    (f := f) (denseSeq (Sym E Q)) (denseRange_denseSeq _) (fun i => hf.2 _) hφ

/-- A pointwise Euclidean bound from all of the coordinate inequalities. -/
theorem dls_scalar_gradient_bound (u : Source m → ℝ) {K : ℝ≥0}
    (hu : DLSScalarBound Ω p u (fun j x => K * b j x)) :
    ∃ V : Source m → Source m, MemLp V p μ ∧ (∀ j, IsWeakPartial Ω u (fun x => V x j) j) ∧
      ∀ᵐ x ∂μ, ‖V x‖ ≤ K * ‖(WithLp.toLp 2 (fun j => b j x) : Source m)‖ := by
  choose g hg hd he using hu.2
  let V (x : Source m) : Source m := WithLp.toLp 2 (fun j => g j x)
  refine ⟨V,MemLp.of_eval_piLp fun j => hg j,hd,?_⟩
  filter_upwards [ae_all_iff.mpr he] with x hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  change ‖g j x‖ ^ 2 ≤ (K : ℝ)^2 * ‖b j x‖^2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,← mul_pow]
  exact sq_le_sq.mpr ((hx j).trans (le_abs_self _))

/-- **DLS Proposition 4.1**. Metric Sobolev membership is equivalent to
the scalar Sobolev property for all Lipschitz tests with a common Lᵖ
gradient bound. The bound is chosen before the test. Even measurability
of the original map follows from the right-hand side. -/
theorem dls_proposition_4_1 (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) :
    MemMetricSobolev Ω p f ↔ ∃ ψ : Source m → ℝ, MemLp ψ p μ ∧ 0 ≤ᵐ[μ] ψ ∧
      ∀ (φ : Sym E Q → ℝ) (K : ℝ≥0), LipschitzWith K φ →
        MemLp (fun x => φ (f x)) p μ ∧
        ∃ V : Source m → Source m, MemLp V p μ ∧
          (∀ j, IsWeakPartial Ω (fun x => φ (f x)) (fun x => V x j) j) ∧
          ∀ᵐ x ∂μ, ‖V x‖ ≤ K * ψ x := by
  constructor
  · rintro ⟨_,_,b,hbnd⟩
    let B (x : Source m) : Source m := WithLp.toLp 2 (fun j => b j x)
    have hB : MemLp B p μ := MemLp.of_eval_piLp fun j => (hbnd.1 j).1
    refine ⟨_,hB.norm,Eventually.of_forall (fun x => norm_nonneg _),fun φ K hφ => ?_⟩
    have h := hbnd.lipschitz_test hp hb hφ
    exact ⟨h.1,dls_scalar_gradient_bound (b := b) (K := K) _ h⟩
  · rintro ⟨ψ,hψ,hpos,h⟩
    let : ProperSpace (Sym E Q) := matching_properSpace
    let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
    let : BorelSpace (Sym E Q) := ⟨rfl⟩
    have ht (T : Sym E Q) := h _ _ (LipschitzWith.dist_left T)
    refine ⟨hp,dls_aemeasurable_of_dense_probes (denseSeq (Sym E Q)) (denseRange_denseSeq _)
      f (fun i => (ht _).1.aemeasurable),fun _ => ψ,fun _ => ⟨hψ,hpos⟩,fun T => ?_⟩
    obtain ⟨hval,V,hV,hD,hg⟩ := ht T
    refine ⟨hval,fun j => ⟨_,?_,hD j,?_⟩⟩
    · exact hV.of_le ((PiLp.continuous_apply _ _ j).comp_aestronglyMeasurable
        hV.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le _ _)
    · filter_upwards [hg] with x hx
      simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using
        (PiLp.norm_apply_le (V x) j).trans hx

end LeanGeometry.QValued
