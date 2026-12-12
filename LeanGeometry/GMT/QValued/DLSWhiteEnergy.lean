module

public import LeanGeometry.GMT.QValued.DLSExtrinsic
import LeanGeometry.GMT.QValued.DLSScalarLocality
import LeanGeometry.GMT.QValued.DLSWhiteEmbedding

/-! # Energy under White's embedding

De Lellis–Spadaro, arXiv:0803.0060v4, Proposition 2.20. We only need
that each configuration has a radius on which distances *from that
configuration* are preserved. Splitting according to the radius and
a nearby member of a dense sequence gives countably many subsets with
isometric restriction. Locality of weak derivatives then suffices.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Bornology Metric
open scoped NNReal ENNReal
attribute [local instance] matchingMetric

/-- Pointed local distance preservation implies a countable cover by
sets on each of which all pairwise distances are preserved. -/
theorem dls_countable_isometry_cover {X Y : Type*} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] [MetricSpace Y] {e : X → Y}
    (he : ∀ x, ∃ δ > (0 : ℝ), ∀ y, dist x y < δ → dist (e x) (e y) = dist x y) :
    ∃ s : ℕ × ℕ → Set X, (∀ x, ∃ k, x ∈ s k) ∧
      ∀ k, ∀ x ∈ s k, ∀ y ∈ s k, dist (e x) (e y) = dist x y := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let T := denseSeq X
  let s (k : ℕ × ℕ) := {x | dist x (T k.2) < r k.1 ∧
    ∀ y, dist x y < 2 * r k.1 → dist (e x) (e y) = dist x y}
  refine ⟨s,fun x => ?_,fun k x hx y hy => hx.2 y ?_⟩
  · obtain ⟨δ,hδ,h⟩ := he x
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨i,hi⟩ := (denseRange_denseSeq X).exists_dist_lt x (show 0 < r n by
      unfold r
      positivity)
    refine ⟨(n,i),hi,fun y hy => h y (hy.trans ?_)⟩
    change 2 * r n < δ
    unfold r
    linarith
  · exact (dist_triangle_right x y (T k.2)).trans_lt (by
      rw [two_mul]
      exact add_lt_add hx.1 hy.1)

variable {m N n Q : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : Source m → Sym E Q} {b : Fin m → Source m → ℝ}
  {ξ : Sym E Q → Source N} {G : Fin m → Source m → Source N}
local notation "μ" => volume.restrict (Ω : Set (Source m))

/-- On each column, the White gradient norm is the least admissible
coordinate bound. The conclusion works at all exponents. -/
theorem dls_white_partial_eq (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hi : Function.Injective ξ) (hξ : LipschitzWith 1 ξ)
    (hloc : ∀ a, ∃ δ > (0 : ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    (hf : IsLeastSobolevBound Ω p f b) (hG : DLSVectorGradient Ω p (ξ ∘ f) G)
    (j : Fin m) : b j =ᵐ[μ] fun x => ‖G j x‖ := by
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let : ProperSpace (Sym E Q) := matching_properSpace
  obtain ⟨s,hcover,he⟩ := dls_countable_isometry_cover hloc
  have hbnd : IsSobolevBound Ω p f (fun i x => ‖G i x‖) := by
    refine ⟨fun i => ⟨(hG.2 i).1.norm,Eventually.of_forall fun _ => norm_nonneg _⟩,fun T => ?_⟩
    have h (k : ℕ × ℕ) := dls_factor_distance (s := s k) (C := 1) hi
      (fun a ha t ht => by rw [he k a ha t ht,NNReal.coe_one,one_mul]) T
    choose φ hφ hφ' using h
    have hu : DLSScalarBound Ω p (fun x => matchingDist (f x) T) b := hf.1.2 T
    refine hu.of_countable_coincidence (w := fun k x => φ k (ξ (f x))) hb hp
      (fun k => ?_) (Eventually.of_forall fun x => ?_)
    · simpa only [Function.comp_apply,NNReal.coe_one,one_mul] using
        hG.lipschitz_test hb hp (hφ k)
    · obtain ⟨k,hk⟩ := hcover (f x)
      exact ⟨k,(hφ' k (f x) hk).symm⟩
  exact EventuallyLE.antisymm (hf.2 _ hbnd j) (hf.1.vectorGradient_le hb hp hξ hG j)

/-- **DLS Proposition 2.20**. For any White embedding the energy density
and its integral are the Euclidean ones. Both gradients are constructed. -/
theorem dls_proposition_2_20 (hb : IsBounded (Ω : Set (Source m)))
    (hi : Function.Injective ξ) (hξ : LipschitzWith 1 ξ)
    (hloc : ∀ a, ∃ δ > (0 : ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t)
    (hf : MemMetricSobolev Ω 2 f) :
    ∃ b G, IsLeastSobolevBound Ω 2 f b ∧ DLSVectorGradient Ω 2 (ξ ∘ f) G ∧
      (∀ᵐ x ∂μ, dlsGradientSize b x = dlsGradientSize (fun j y => ‖G j y‖) x) ∧
      HasDirichletEnergy Ω f (∫ x in (Ω : Set (Source m)), ∑ j, ‖G j x‖ ^ 2) := by
  obtain ⟨b,hbnd⟩ := hf.exists_least_bound Ω.isOpen hb
  obtain ⟨G,hG⟩ := hbnd.1.vectorGradient hb hf.1 hξ
  have he := ae_all_iff.mpr (dls_white_partial_eq hb hf.1 hi hξ hloc hbnd hG)
  have he' : (fun x => ∑ j, b j x ^ 2) =ᵐ[μ] (fun x => ∑ j, ‖G j x‖ ^ 2) := by
    filter_upwards [he] with x hx
    exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (hx j)
  exact ⟨b,G,hbnd,hG,he'.fun_comp Real.sqrt,hf,b,hbnd,(integral_congr_ae he').symm⟩

/-- A single Euclidean embedding preserving the Dirichlet energy on
every bounded open set, simultaneously for all data. -/
theorem dls_white_energy_embedding (Q n : ℕ) [NeZero Q] [NeZero n] :
    ∃ (N : ℕ) (C : ℝ) (ξ : Sym (Source n) Q → Source N),
      0 < C ∧ Function.Injective ξ ∧ LipschitzWith 1 ξ ∧
      (∀ s t, dist s t ≤ C * dist (ξ s) (ξ t)) ∧
      (∀ a, ∃ δ > (0 : ℝ), ∀ t, dist a t < δ → dist (ξ a) (ξ t) = dist a t) ∧
      ∀ (m : ℕ) (Ω : Opens (Source m)), IsBounded (Ω : Set (Source m)) →
      ∀ f : Source m → Sym (Source n) Q, MemMetricSobolev Ω 2 f →
        ∃ G, DLSVectorGradient Ω 2 (ξ ∘ f) G ∧
          HasDirichletEnergy Ω f (∫ x in (Ω : Set (Source m)), ∑ j, ‖G j x‖ ^ 2) := by
  obtain ⟨N,C,hC,ξ,hi,hξ,hinv,hloc⟩ := white_bilipschitz_embedding Q n
  refine ⟨N,C,ξ,hC,hi,hξ,hinv,hloc,?_⟩
  intro m Ω hb f hf
  obtain ⟨_,G,_,hG,_,hD⟩ := dls_proposition_2_20 hb hi hξ hloc hf
  exact ⟨G,hG,hD⟩

end LeanGeometry.QValued
