module

public import LeanGeometry.GMT.QValued.DLSPairGradient
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction
import LeanGeometry.GMT.QValued.DLSLipschitz
import LeanGeometry.GMT.QValued.IntrinsicEnergy

/-! # Joining two Sobolev configurations

DLS, §3.2.2. Multiset addition is short from the ℓ² product.
In particular it gives an upper bound for the energy of a competitor
obtained by replacing only one part of a decomposition.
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

/-- Join two configurations, keeping all multiplicities, including coincidences. -/
@[expose] def dlsJoin (hc : K + L = Q) (A : Sym E K) (B : Sym E L) : Sym E Q :=
  ⟨A.val + B.val, by rw [Multiset.card_add,A.property,B.property,hc]⟩

omit [NormedAddCommGroup E] in
@[simp] theorem dlsJoin_val (hc : K + L = Q) (A : Sym E K) (B : Sym E L) :
    (dlsJoin hc A B).val = A.val + B.val := rfl

theorem dlsJoin_short (hc : K + L = Q) :
    LipschitzWith 1 (fun z : WithLp 2 (Sym E K × Sym E L) => dlsJoin hc z.fst z.snd) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dls_product_dist x y]
  apply Real.le_sqrt_of_sq_le
  exact matchingDist_sq_le_add (dlsJoin_val hc x.fst x.snd).symm
    (dlsJoin_val hc y.fst y.snd).symm

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of a common bound implies measurability of the metric map. -/
theorem IsSobolevBound.memMetric {s : Set (Source m)} (hf : IsSobolevBound s p f b)
    (hp : 1 ≤ p) : MemMetricSobolev s p f := by
  refine ⟨hp,?_,b,hf⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨f 0⟩
  let : MeasurableSpace (Sym E Q) := borel _
  let : BorelSpace (Sym E Q) := ⟨rfl⟩
  exact dls_aemeasurable_of_dense_probes (denseSeq _) (denseRange_denseSeq _) f
    fun _ => (hf.2 _).1.aemeasurable

theorem IsSobolevBound.short_comp (hf : IsSobolevBound Ω p f b)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) {θ : Sym E Q → Sym E K}
    (hθ : LipschitzWith 1 θ) : IsSobolevBound Ω p (θ ∘ f) b := by
  refine ⟨hf.1,fun T => ?_⟩
  have h : LipschitzWith 1 (fun x => matchingDist (θ x) T) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (dist_dist_dist_le_left (θ x) (θ y) T).trans (hθ.dist_le_mul x y)
  have he := hf.lipschitz_test (Ω := Ω) hp hb h
  simp only [NNReal.coe_one,one_mul] at he
  exact he

/-- A short operation on the ℓ² product gives a common directional bound. -/
theorem IsSobolevBound.short_binary (hg : IsSobolevBound Ω p g b) (hh : IsSobolevBound Ω p h c)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) {R : Sym E K → Sym E L → Sym E Q}
    (hR : ∀ A B A' B', matchingDist (R A B) (R A' B') ^ 2 ≤
      matchingDist A A' ^ 2 + matchingDist B B' ^ 2) :
    IsSobolevBound Ω p (fun x => R (g x) (h x))
      (fun j x => Real.sqrt ((b j x)^2 + (c j x)^2)) := by
  let : ProperSpace (Sym E K) := matching_properSpace
  let : ProperSpace (Sym E L) := matching_properSpace
  let P := WithLp 2 (Sym E K × Sym E L)
  let : Nonempty P := ⟨WithLp.toLp 2 (g 0,h 0)⟩
  have hm (j : Fin m) := dls_pair_bound_memLp (hg.1 j).1 (hh.1 j).1
  refine ⟨fun j => ⟨hm j,Eventually.of_forall fun x => Real.sqrt_nonneg _⟩,fun T => ?_⟩
  have hl : LipschitzWith 1 (fun z : P => matchingDist (R z.fst z.snd) T) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dls_product_dist]
    exact (dist_dist_dist_le_left _ _ T).trans (Real.le_sqrt_of_sq_le (hR _ _ _ _))
  have he := dls_lipschitz_of_distance_bounds (Ω := Ω) hb hp hm
    (f := fun x => WithLp.toLp 2 (g x,h x)) (denseSeq P) (denseRange_denseSeq P)
    (fun i => dls_product_distance_bound hb hp hg hh _) hl
  simp only [NNReal.coe_one,one_mul] at he
  exact he

/-- A common directional bound for the union, for all Sobolev exponents. -/
theorem IsSobolevBound.join (hg : IsSobolevBound Ω p g b) (hh : IsSobolevBound Ω p h c)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p) (hc : K + L = Q) :
    IsSobolevBound Ω p (fun x => dlsJoin hc (g x) (h x))
      (fun j x => Real.sqrt ((b j x)^2 + (c j x)^2)) :=
  hg.short_binary hh hb hp (fun A B A' B' =>
    matchingDist_sq_le_add (dlsJoin_val hc A B).symm (dlsJoin_val hc A' B').symm)

/-- Energy bound for a short operation on the ℓ² product. -/
theorem HasDirichletEnergy.short_binary_le {D₁ D₂ : ℝ} (hg : HasDirichletEnergy Ω g D₁)
    (hh : HasDirichletEnergy Ω h D₂) (hb : IsBounded (Ω : Set (Source m))) {R : Sym E K → Sym E L → Sym E Q}
    (hR : ∀ A B A' B', matchingDist (R A B) (R A' B') ^ 2 ≤
      matchingDist A A' ^ 2 + matchingDist B B' ^ 2) :
    ∃ D, HasDirichletEnergy Ω (fun x => R (g x) (h x)) D ∧ D ≤ D₁ + D₂ := by
  obtain ⟨_,b,hb',rfl⟩ := hg
  obtain ⟨_,c,hc',rfl⟩ := hh
  have hu := hb'.1.short_binary (Ω := Ω) hc'.1 hb (by norm_num) hR
  have hf := hu.memMetric (by norm_num)
  obtain ⟨d,hd⟩ := hf.exists_least_bound Ω.isOpen hb
  refine ⟨_,⟨hf,d,hd,rfl⟩,?_⟩
  have hi : Integrable (fun x => ∑ j, (b j x)^2) μ :=
    integrable_finsetSum Finset.univ fun j _ => (hb'.1.1 j).1.integrable_sq
  have hi' : Integrable (fun x => ∑ j, (c j x)^2) μ :=
    integrable_finsetSum Finset.univ fun j _ => (hc'.1.1 j).1.integrable_sq
  rw [← integral_add hi hi']
  refine integral_mono_ae
    (integrable_finsetSum Finset.univ fun j _ => (hd.1.1 j).1.integrable_sq) (hi.add hi') ?_
  filter_upwards [ae_all_iff.mpr (hd.2 _ hu),ae_all_iff.mpr fun j => (hd.1.1 j).2] with x hx hy
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact (pow_le_pow_left₀ (hy j) (hx j) 2).trans (Real.sq_sqrt (by positivity)).le

/-- The energy of an unordered union is at most the sum of the energies. -/
theorem HasDirichletEnergy.join_le {D₁ D₂ : ℝ} (hg : HasDirichletEnergy Ω g D₁)
    (hh : HasDirichletEnergy Ω h D₂) (hb : IsBounded (Ω : Set (Source m))) (hc : K + L = Q) :
    ∃ D, HasDirichletEnergy Ω (fun x => dlsJoin hc (g x) (h x)) D ∧ D ≤ D₁ + D₂ :=
  hg.short_binary_le hh hb (fun A B A' B' =>
    matchingDist_sq_le_add (dlsJoin_val hc A B).symm (dlsJoin_val hc A' B').symm)

end LeanGeometry.QValued
