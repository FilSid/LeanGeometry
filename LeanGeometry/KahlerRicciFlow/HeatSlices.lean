module

public import LeanGeometry.KahlerRicciFlow.MetricLinearization
import all LeanGeometry.KahlerRicciFlow.MetricLinearization
import all LeanGeometry.KahlerRicciFlow.ShiftJets
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Continuous time slices of the inverse metric

For the linearization in KAWA §3.3, clamp time to a chosen subinterval.
The Hölder norm of each inverse metric entry varies continuously in both
endpoints, including along the diagonal giving the frozen operators.
-/

public section
namespace KAWA
open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
local notation "D" => (↥J × ↥J)
variable {n : ℕ} {α : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private noncomputable def sliceMap (d : D) (p : ℝ × V) : ℝ × V :=
  (max d.1.val (min p.1 d.2.val),p.2)

private theorem sliceMap_mem {K : Set V} (d : D) {p : ℝ × V} (hp : p ∈ J ×ˢ K) :
    sliceMap d p ∈ J ×ˢ K :=
  ⟨⟨le_max_of_le_left d.1.property.1,
    max_le d.1.property.2 (min_le_of_left_le hp.1.2)⟩,hp.2⟩

private theorem sliceMap_lipschitz :
    LipschitzWith 1 (fun x : D × (ℝ × V) ↦ sliceMap x.1 x.2) := by
  have h₁ : LipschitzWith 1 (fun x : D × (ℝ × V) ↦ x.1.1.val) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      simp only [Prod.dist_eq]
      exact le_max_of_le_left (le_max_left _ _)
  have h₂ : LipschitzWith 1 (fun x : D × (ℝ × V) ↦ x.1.2.val) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      simp only [Prod.dist_eq]
      exact le_max_of_le_left (le_max_right _ _)
  have ht : LipschitzWith 1 (fun x : D × (ℝ × V) ↦ x.2.1) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      simp only [Prod.dist_eq]
      exact le_max_of_le_right (le_max_left _ _)
  have hz : LipschitzWith 1 (fun x : D × (ℝ × V) ↦ x.2.2) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul]
      simp only [Prod.dist_eq]
      exact le_max_of_le_right (le_max_right _ _)
  simpa only [max_self, sliceMap] using (h₁.max (ht.min h₂)).prodMk hz

private theorem sliceMap_difference {K : Set V} {A : ℝ × V → ℝ} {C : ℝ≥0}
    (hA : LipschitzOnWith C A (J ×ˢ K)) (a b : D)
    {p : ℝ × V} (hp : p ∈ J ×ˢ K) :
    ‖A (sliceMap a p) - A (sliceMap b p)‖ ≤ C * dist a b := by
  rw [← dist_eq_norm]
  refine (hA.dist_le_mul _ (sliceMap_mem a hp) _ (sliceMap_mem b hp)).trans
    (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  have h := (sliceMap_lipschitz (n := n)).dist_le_mul (a,p) (b,p)
  have h' : dist (a,p) (b,p) = dist a b := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [NNReal.coe_one, one_mul, h'] at h
  exact h

private theorem sliceMap_change {K : Set V} {A : ℝ × V → ℝ} {C : ℝ≥0}
    (hA : LipschitzOnWith C A (J ×ˢ K)) (a : D)
    {p q : ℝ × V} (hp : p ∈ J ×ˢ K) (hq : q ∈ J ×ˢ K) :
    ‖A (sliceMap a p) - A (sliceMap a q)‖ ≤ C * dist p q := by
  rw [← dist_eq_norm]
  refine (hA.dist_le_mul _ (sliceMap_mem a hp) _ (sliceMap_mem a hq)).trans
    (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  have h := (sliceMap_lipschitz (n := n)).dist_le_mul (a,p) (a,q)
  have h' : dist (a,p) (a,q) = dist p q := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  rw [NNReal.coe_one, one_mul, h'] at h
  exact h

private theorem sliceMap_increment {K : Set V} {A : ℝ × V → ℝ} {C : ℝ≥0}
    (hA : LipschitzOnWith C A (J ×ˢ K)) (hα : 0 < α) (hl : α < 1) (a b : D)
    {p q : ℝ × V} (hp : p ∈ J ×ˢ K) (hq : q ∈ J ×ˢ K) :
    ‖((A (sliceMap a p) - A (sliceMap b p)) -
        (A (sliceMap a q) - A (sliceMap b q))) /
      (dist p.2 q.2 ^ 2 + |p.1-q.1|) ^ (α / 2)‖ ≤
        2 * (C : ℝ) * dist a b ^ (1 - α) := by
  have ht : 0 ≤ (dist p.2 q.2 ^ 2 + |p.1-q.1|) ^ (α / 2) := by positivity
  rw [norm_div, Real.norm_of_nonneg ht]
  rcases ht.eq_or_lt with h|h
  · rw [← h, div_zero]
    positivity
  refine (div_le_iff₀ h).mpr (le_trans ?_
    (mul_le_mul_of_nonneg_left (product_parabolic hα hp hq) (by positivity)))
  apply interpolate_increment dist_nonneg dist_nonneg (by positivity) hα hl
  · rw [sub_sub_sub_comm, mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (sliceMap_change hA a hp hq) (sliceMap_change hA b hp hq))
  rw [mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (sliceMap_difference hA a b hp) (sliceMap_difference hA a b hq))

private theorem slice_lipschitz {U K : Set V} (hK : IsCompact K) (hu : K ⊆ U)
    {f : ℝ → V → ℝ} (hf : LocallySmoothOnProduct J U f) :
    ∃ C, LipschitzOnWith C (fun p ↦ f p.1 p.2) (J ×ˢ K) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod hK)
  intro p hp
  obtain ⟨G,hG,he⟩ := hf p.1 p.2 hp.1 (hu hp.2)
  obtain ⟨C,s,hs,hL⟩ := (hG.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  refine ⟨C,s ∩ {q | f q.1 q.2 = G q},inter_mem (mem_nhdsWithin_of_mem_nhds hs)
    (he.filter_mono (nhdsWithin_mono _ (prod_mono_right hu))),?_⟩
  intro x hx y hy
  dsimp only
  rw [show f x.1 x.2 = G x from hx.2, show f y.1 y.2 = G y from hy.2]
  exact hL hx.1 hy.1

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {e : X → Chart n X}

local notation "P" => ChartPoints s K
local notation "G" => (chartPieces s K α)

private noncomputable def sliceError (C α : ℝ) (a b : D) : ℝ :=
  C * dist a b + 2 * C * dist a b ^ (1 - α)

private theorem sliceError_tendsto (C : ℝ) (hl : α < 1) (b : D) :
    Tendsto (fun a ↦ sliceError C α a b) (𝓝 b) (𝓝 0) := by
  have h : Continuous (fun a ↦ sliceError C α a b) :=
    (continuous_const.mul (continuous_id.dist continuous_const)).add
      (continuous_const.mul ((Real.continuous_rpow_const (sub_pos.mpr hl).le).comp
        (continuous_id.dist continuous_const)))
  simpa only [sliceError, dist_self, Real.zero_rpow (sub_pos.mpr hl).ne', mul_zero, add_zero]
    using h.tendsto b

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem exists_slice_difference (A : X → ℝ × V → ℝ) {C : ℝ≥0}
    (hA : ∀ i : ↥s, LipschitzOnWith C (A i) (J ×ˢ K i))
    (hα : 0 < α) (hl : α < 1) (a b : D) :
    ∃ g : ↥G, ‖g‖ ≤ sliceError C α a b ∧ ∀ p : P,
      g.val.1 p = A p.1 (sliceMap a p.2.val) - A p.1 (sliceMap b p.2.val) := by
  let B := fun p : P ↦ A p.1 (sliceMap a p.2.val) - A p.1 (sliceMap b p.2.val)
  have h₁ (p : P) : ‖B p‖ ≤ sliceError C α a b :=
    (sliceMap_difference (hA p.1) a b p.2.property).trans
      (le_add_of_nonneg_right (by positivity))
  have h₂ (i : ↥s) (p q : ↥(J ×ˢ K i)) :
      ‖(B ⟨i,p⟩ - B ⟨i,q⟩) / (dist p.val.2 q.val.2 ^ 2 + |p.val.1-q.val.1|) ^ (α/2)‖ ≤
        sliceError C α a b :=
    (sliceMap_increment (hA i) hα hl a b p.property q.property).trans
      (le_add_of_nonneg_left (by positivity))
  have hex : ∃ g : ↥G, ∀ p, g.val.1 p = B p :=
    holderGraph.exists_of_bound B h₁ (fun q ↦ h₂ q.1 q.2.1 q.2.2)
  obtain ⟨g,hg⟩ := hex
  refine ⟨g,(holderGraph.norm_le_iff g (by unfold sliceError; positivity)).mpr ⟨?_,?_⟩,hg⟩
  · intro p
    rw [hg]
    exact h₁ p
  intro q
  rw [hg,hg]
  exact h₂ q.1 q.2.1 q.2.2

private theorem slice_family
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1) (F : X → ℝ → V → ℝ)
    (hF : ∀ i, LocallySmoothOnProduct J (e i).val.target (F i)) :
    ∃ f : D → ↥G, Continuous f ∧ ∀ a (p : P),
      (f a).val.1 p = F p.1 (max a.1.val (min p.2.val.1 a.2.val)) p.2.val.2 := by
  choose C hC using fun i ↦ slice_lipschitz (hK i).1 (hK i).2 (hF i)
  let B := ∑ i ∈ s, C i
  let A := fun i (p : ℝ × V) ↦ F i p.1 p.2
  have hA (i : ↥s) : LipschitzOnWith B (A i) (J ×ˢ K i) :=
    (hC i).weaken (Finset.single_le_sum (fun _ _ ↦ zero_le) i.property)
  let o : D := (⟨0,left_mem_Icc.mpr zero_le_one⟩,⟨1,right_mem_Icc.mpr zero_le_one⟩)
  obtain ⟨u,hu⟩ := piece_of_smooth (s := s) hK hα hl F hF
  choose g _ hg using fun a ↦ exists_slice_difference A hA hα hl a o
  let f := fun a ↦ g a + u
  have hf (a : D) (p : P) : (f a).val.1 p = A p.1 (sliceMap a p.2.val) := by
    have hid : sliceMap o p.2.val = p.2.val := by
      simp only [sliceMap,o,min_eq_left p.2.property.1.2,max_eq_right p.2.property.1.1]
    change (g a).val.1 p + u.val.1 p = _
    rw [hg,hid,hu]
    exact sub_add_cancel _ _
  refine ⟨f,continuous_iff_continuousAt.mpr (fun b ↦ ?_),hf⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun a ↦ ?_) (sliceError_tendsto B hl b)
  obtain ⟨v,hv,he⟩ := exists_slice_difference A hA hα hl a b
  have h : f a - f b = v := by
    apply holderGraph.ext
    intro p
    change (f a).val.1 p - (f b).val.1 p = v.val.1 p
    rw [hf,hf,he]
  rw [dist_eq_norm,h]
  exact hv

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ℝ → ↥(closedForms n X)} {S : ℝ}

/-- Inverse coefficients of a smooth Kähler path clamped to a time
interval vary continuously in the chart Hölder graph. On the diagonal
this is the family of coefficients frozen at a single time. -/
theorem SmoothMetricFamily.exists_inverse_slices (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1) (L : M →L[ℝ] ℝ) :
    ∃ f : D → ↥G, Continuous f ∧ ∀ d (p : P),
      (f d).val.1 p =
        L ((metricMatrix (w (max d.1.val (min p.2.val.1 d.2.val))) (e p.1) p.2.val.2)⁻¹) := by
  apply slice_family hK hα hl (fun i t z ↦ L ((metricMatrix (w t) (e i) z)⁻¹))
  intro i t z ht hz
  have hsub : J ⊆ Ico 0 S := fun _ hu ↦ ⟨hu.1,hu.2.trans_lt hS⟩
  obtain ⟨A,hA,he⟩ := hw (e i) t z (hsub ht) hz
  have hi : IsUnit (A (t,z)).det := by
    rw [← he.eq_of_nhdsWithin ⟨hsub ht,hz⟩]
    exact isUnit_iff_ne_zero.mpr (metricMatrix_posDef (hp t ht) (e i) hz).det_pos.ne'
  refine ⟨fun p ↦ L ((A p)⁻¹),L.contDiff.contDiffAt.comp (t,z)
    ((inverse_smooth hi).comp (t,z) hA),?_⟩
  exact (he.fun_comp (fun m ↦ L (m⁻¹))).filter_mono
    (nhdsWithin_mono _ (prod_mono_left hsub))

end KAWA
