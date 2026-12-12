module

public import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSDenseGradient

/-! # Separating two Sobolev factors

For DLS Proposition 3.6, a pair of factors short for the product
distance has total energy bounded by the original energy. Test with
two arbitrary distances simultaneously, then take the two countable
suprema in the formula for the least weak partial derivatives.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Set Metric Bornology
open scoped ENNReal
attribute [local instance] matchingMetric
variable {m K L Q : ℕ} {Ω : Opens (Source m)} {p : ℝ≥0∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : Source m → Sym E Q} {G : Sym E Q → Sym E K} {H : Sym E Q → Sym E L}
  {b : Fin m → Source m → ℝ}
local notation "μ" => volume.restrict (Ω : Set (Source m))

private theorem iSup_sq_le {u : ℕ → ℝ} {a : ℝ} (h : ∀ i, |u i|^2 ≤ a) :
    (⨆ i, |u i|)^2 ≤ a := by
  have hl (i : ℕ) := Real.le_sqrt_of_sq_le (h i)
  have hn := (abs_nonneg (u 0)).trans
    (le_ciSup (f := fun i => |u i|) ⟨_,forall_mem_range.mpr hl⟩ 0)
  exact (Real.le_sqrt hn ((sq_nonneg _).trans (h 0))).mp (ciSup_le hl)

private theorem sup_pair_sq {u v : ℕ → ℝ} {a : ℝ}
    (h : ∀ i k, u i ^ 2 + v k ^ 2 ≤ a) :
    (⨆ i, |u i|)^2 + (⨆ k, |v k|)^2 ≤ a := by
  refine le_sub_iff_add_le.mp (iSup_sq_le fun i => ?_)
  rw [sq_abs,le_sub_iff_add_le,add_comm]
  refine le_sub_iff_add_le.mp (iSup_sq_le fun k => ?_)
  rw [sq_abs,le_sub_iff_add_le,add_comm]
  exact h i k

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Both factors of a short map into an ℓ² product are short. -/
theorem dls_short_factors (hs : ∀ A B, matchingDist (G A) (G B)^2 +
    matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2) :
    LipschitzWith 1 G ∧ LipschitzWith 1 H := by
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hs x y)) dist_nonneg
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (hs x y)) dist_nonneg

/-- The squared derivative bounds add in the product. -/
theorem IsSobolevBound.short_pair (hf : IsSobolevBound Ω p f b)
    (hb : IsBounded (Ω : Set (Source m))) (hp : 1 ≤ p)
    (hs : ∀ A B, matchingDist (G A) (G B)^2 +
      matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2) :
    ∃ c d, IsLeastSobolevBound Ω p (G ∘ f) c ∧ IsLeastSobolevBound Ω p (H ∘ f) d ∧
      ∀ j, ∀ᵐ x ∂μ, (c j x)^2 + (d j x)^2 ≤ (b j x)^2 := by
  let : ProperSpace (Sym E K) := matching_properSpace
  let : ProperSpace (Sym E L) := matching_properSpace
  let : Nonempty (Sym E K) := ⟨G (f 0)⟩
  let : Nonempty (Sym E L) := ⟨H (f 0)⟩
  let T := denseSeq (Sym E K)
  let U := denseSeq (Sym E L)
  obtain ⟨hG,hH⟩ := dls_short_factors hs
  have hg := hf.short_comp hb hp hG
  have hh := hf.short_comp hb hp hH
  choose g h₁ h₂ _ using fun j i => (hg.2 (T i)).2 j
  choose h h₃ h₄ _ using fun j i => (hh.2 (U i)).2 j
  have gc := (hg.memMetric hp).isLeastSobolevBound_iSup Ω.isOpen hb (denseRange_denseSeq _)
    (g := g) (fun j i => ⟨h₁ j i,h₂ j i⟩)
  have hc := (hh.memMetric hp).isLeastSobolevBound_iSup Ω.isOpen hb (denseRange_denseSeq _)
    (g := h) (fun j i => ⟨h₃ j i,h₄ j i⟩)
  refine ⟨_,_,gc,hc,fun j => ?_⟩
  have hpairs (i k : ℕ) : ∀ᵐ x ∂μ, (g j i x)^2 + (h j k x)^2 ≤ (b j x)^2 := by
    let φ (A : Sym E Q) := dlsPair (matchingDist (G A) (T i)) (matchingDist (H A) (U k))
    have hl : LipschitzWith 1 φ := by
      apply LipschitzWith.of_dist_le_mul
      intro A B
      simp only [φ,dlsPair_dist,NNReal.coe_one,one_mul]
      apply Real.sqrt_le_iff.mpr
      refine ⟨dist_nonneg,le_trans (add_le_add ?_ ?_) (hs A B)⟩
      · exact pow_le_pow_left₀ dist_nonneg (dist_dist_dist_le_left (G A) (G B) (T i)) 2
      · exact pow_le_pow_left₀ dist_nonneg (dist_dist_dist_le_left (H A) (H B) (U k)) 2
    have hv := dls_pair_gradient (Ω := Ω) (G := fun j => g j i) (H := fun j => h j k)
      hp (hg.2 (T i)).1 (hh.2 (U k)).1 (fun j => ⟨h₁ j i,h₂ j i⟩)
      (fun j => ⟨h₃ j k,h₄ j k⟩)
    filter_upwards [hf.vectorGradient_le hb hp hl hv j] with x hx
    rw [dlsPair_norm] at hx
    exact (Real.sqrt_le_iff.mp hx).2
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hpairs i)] with x hx
  exact sup_pair_sq (u := fun i => g j i x) (v := fun k => h j k x) hx

/-- The joint energy bound used to compare each factor with arbitrary
competitors, without requiring those competitors to stay separated. -/
theorem HasDirichletEnergy.short_pair {D : ℝ} (hf : HasDirichletEnergy Ω f D)
    (hb : IsBounded (Ω : Set (Source m)))
    (hs : ∀ A B, matchingDist (G A) (G B)^2 +
      matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2) :
    ∃ D₁ D₂, HasDirichletEnergy Ω (G ∘ f) D₁ ∧ HasDirichletEnergy Ω (H ∘ f) D₂ ∧
      D₁ + D₂ ≤ D := by
  obtain ⟨_,b,hb',rfl⟩ := hf
  obtain ⟨c,d,hc,hd,hbound⟩ := hb'.1.short_pair (Ω := Ω) hb (by norm_num) hs
  refine ⟨_,_,⟨hc.1.memMetric (by norm_num),c,hc,rfl⟩,
    ⟨hd.1.memMetric (by norm_num),d,hd,rfl⟩,?_⟩
  have hi : Integrable (fun x => ∑ j, (c j x)^2) μ :=
    integrable_finsetSum Finset.univ fun j _ => (hc.1.1 j).1.integrable_sq
  have hi' : Integrable (fun x => ∑ j, (d j x)^2) μ :=
    integrable_finsetSum Finset.univ fun j _ => (hd.1.1 j).1.integrable_sq
  rw [← integral_add hi hi']
  refine integral_mono_ae (hi.add hi')
    (integrable_finsetSum Finset.univ fun j _ => (hb'.1.1 j).1.integrable_sq) ?_
  filter_upwards [ae_all_iff.mpr hbound] with x hx
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hx j

end LeanGeometry.QValued
