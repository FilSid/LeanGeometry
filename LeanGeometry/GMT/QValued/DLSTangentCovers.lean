module

public import LeanGeometry.GMT.QValued.DLSCoverDimension
public import LeanGeometry.GMT.QValued.DLSPlanarCollapse

/-! # Passing a Hausdorff dimension bound from all blow-ups to a zero set -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {x : Source m} {α : ℝ} {ρ : ℕ → ℝ}
local notation "X" => Source m
local notation "Z" => Sym (Source n) Q
local notation "o" => Sym.replicate Q (0:Source n)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

private theorem scale_cover {U : ℕ → Set X} {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (h : ∀ y ∈ closedBall (0:X) 1, f (x + r • y) = o → y ∈ ⋃ j, U j)
    (hc : (∑' j, ediam (U j) ^ s) ≤ ((1:ℝ≥0∞) / 2) ^ s)
    {A : Set X} (hA : ∀ y ∈ A, f y = o) : DLSLocalCover A s x r := by
  let F := fun y : X => x + r • y
  have hF : LipschitzWith (⟨r,hr.le⟩ : ℝ≥0) F := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simp only [F,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos hr]
    exact le_rfl
  refine ⟨fun j => F '' U j,?_,?_⟩
  · intro y hy
    let z := r⁻¹ • (y-x)
    have hz : z ∈ closedBall (0:X) 1 := by
      rw [mem_closedBall,dist_zero_right]
      unfold z
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,← dist_eq_norm,
        inv_mul_le_iff₀ hr,mul_one]
      exact mem_closedBall.mp hy.2
    have he : F z = y := by simp only [F,z,smul_inv_smul₀ hr.ne',add_sub_cancel]
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h z hz (show f (F z) = o by rw [he,hA _ hy.1]))
    exact mem_iUnion.mpr ⟨j,z,hj,he⟩
  refine (ENNReal.tsum_le_tsum (fun j =>
    ENNReal.rpow_le_rpow (hF.ediam_image_le (U j)) hs.le)).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le]
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hc _).trans_eq ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hs.le,ENNReal.ofReal_eq_coe_nnreal hr.le,
    div_eq_mul_inv,div_eq_mul_inv,one_mul]
  rfl

private theorem captures_zeros (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop)
    {V : Set X} (hV : IsOpen V) (hs : {y | g y = o} ⊆ V) :
    ∀ᶠ j in atTop, ∀ y ∈ closedBall (0:X) 1, f (x + ρ j • y) = o → y ∈ V := by
  by_contra hn
  obtain ⟨d,hd,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at he
  choose y hy hz hv using he
  obtain ⟨z,_,l,hl,htl⟩ := (isCompact_closedBall (0:X) 1).tendsto_subseq hy
  have ht' : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ (d (l j)))) g atTop := by
    intro u hu w
    obtain ⟨T,hT,h⟩ := ht u hu w
    exact ⟨T,hT,(hd.comp hl.tendsto_atTop).eventually h⟩
  have he' : g z = o := dls_blowup_zero_limit (ρ:=ρ ∘ d ∘ l) hg ht' htl
    (Eventually.of_forall fun j => hz (l j))
  exact (isClosed_compl_iff.mpr hV).mem_of_tendsto htl
    (Eventually.of_forall fun j => hv (l j)) (hs he')

/-- Dimension transfer. The input can be restricted to an arbitrary subset
of the zero set. Only tangents along subsequences are required. -/
theorem dls_dimH_of_tangents {A : Set X} {D : ℝ≥0∞} (hA : ∀ x ∈ A, f x = o)
    (h : ∀ x ∈ A, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop 𝓝₊ →
      ∃ (d : ℕ → ℕ) (g : X → Z), StrictMono d ∧ Continuous g ∧
        TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ (d j))) g atTop ∧
        dimH {y | g y = o} ≤ D) :
    dimH A ≤ D := by
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
  have hs₀ : 0 < (s:ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (bot_le.trans_lt hs))
  apply hs'.not_ge
  rw [← ENNReal.ofReal_coe_nnreal]
  apply dls_dimH_le_of_local_covers hs₀
  intro x hx
  by_contra hbad
  obtain ⟨r,hr,hfail⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  obtain ⟨d,g,hd,hg,ht,hD⟩ := h x hx r hr
  obtain ⟨U,ho,hu,hc⟩ := dls_open_cover_of_hausdorff_null hs₀
    (hausdorffMeasure_of_dimH_lt (hD.trans_lt hs))
    (ENNReal.rpow_pos_of_nonneg (show (0:ℝ≥0∞) < 1/2 from ENNReal.div_pos one_ne_zero (by norm_num)) hs₀.le)
  have he := captures_zeros (ρ:=r ∘ d) hg ht (isOpen_iUnion ho) hu
  obtain ⟨j,hj,hj'⟩ := (he.and ((hr.comp hd.tendsto_atTop).eventually
    (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝₊, t ∈ Ioi 0))).exists
  exact hfail (d j) (scale_cover hs₀ hj' hj hc hA)

end LeanGeometry.QValued
