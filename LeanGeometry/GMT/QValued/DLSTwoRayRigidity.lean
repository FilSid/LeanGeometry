module

public import LeanGeometry.GMT.QValued.DLSTwoRayFactor
import LeanGeometry.GMT.QValued.DLSHarmonicSheet
import LeanGeometry.GMT.QValued.DLSTraceBall
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Rigidity of centered Dirichlet minimizers on two rays -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source (m+1))} {f g : Source (m+1) → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source (m+1)))

variable {x y : Source (m+1)} {r R α : ℝ}
local notation "X" => Source (m+1)
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


private theorem choose_nonzero_sheet (hA : A ≠ o) : ∃ a ∈ A, a ≠ 0 := by
  by_contra! hn
  have h : sheets A = fun _ => 0 :=
    funext fun i => hn _ ((sheets_range A _).mpr ⟨i,rfl⟩)
  apply hA
  apply Subtype.ext
  rw [← ofFn_sheets A,h,List.ofFn_const,Multiset.coe_replicate,Sym.val_replicate]

private theorem choose_nonnegative_sheet [NeZero Q]
    (a : Y) (hB : sheetBarycenter B' = 0) : ∃ b ∈ B', 0 ≤ ⟪a,b⟫ := by
  by_contra! hn
  have hs : ∑ i, ⟪a,sheets B' i⟫ < 0 :=
    Finset.sum_neg (fun i _ => hn _ ((sheets_range B' _).mpr ⟨i,rfl⟩)) Finset.univ_nonempty
  have ht : ⟪a,sheetBarycenter B'⟫ < 0 := by
    rw [sheetBarycenter,real_inner_smul_right,inner_sum]
    have hQ := NeZero.pos Q
    exact mul_neg_of_pos_of_neg (by positivity) hs
  rw [hB,inner_zero_right] at ht
  exact (lt_irrefl _) ht

private theorem split_singleton {a : Y} (ha : a ∈ A) :
    ∃ D : Sym Y (Q-1), A.val = (Sym.replicate 1 a).val + D.val := by
  classical
  have hm : a ∈ A.val := Sym.mem_coe.mpr ha
  refine ⟨⟨A.val.erase a,by rw [Multiset.card_erase_of_mem hm,A.property];rfl⟩,?_⟩
  simp only [Sym.val_replicate,Multiset.replicate_one,Multiset.singleton_add,Multiset.cons_erase hm]

private theorem one_dilate (t : ℝ) (a : Y) :
    dlsOne (dilate t (Sym.replicate 1 a)) = t • a := by
  have he : dilate t (Sym.replicate 1 a) = Sym.replicate 1 (t • a) := by
    apply Subtype.ext
    change Multiset.map (t • ·) (Sym.replicate 1 a).val = _
    rw [Sym.val_replicate,Multiset.map_replicate,Sym.val_replicate]
  rw [he,dlsOne,dls_singleton_value]

private theorem one_harnack {u : X → Sym Y 1} (hu : Continuous u) (a : Y)
    (hmin : IsDirMinimizing ⟨ball (0:X) (4 * r),isOpen_ball⟩ u)
    (hn : ∀ y, 0 ≤ ⟪a,dlsOne (u y)⟫) (hx : x ∈ ball (0:X) r)
    (hz : dlsOne (u 0) = 0) : ⟪a,dlsOne (u x)⟫ ≤ 0 := by
  have hΩ := IsDLSLipschitzDomain.ball (n:=m) 0 (4*r)
  obtain ⟨_,hd,_⟩ := id hmin
  obtain ⟨_,hw⟩ := dls_one_lift_exists hΩ isBounded_ball hd.1
  obtain ⟨g,hg,he⟩ := (hw.harmonic_iff hΩ isBounded_ball).mp hmin
  have he' := Measure.eqOn_open_of_ae_eq he isOpen_ball
    (dlsOne_isometry.continuous.comp hu).continuousOn hg.continuousOn
  have ht := hg.comp_CLM (innerSL ℝ a)
  have hn' (y : X) (hy : y ∈ ball 0 (4*r)) : 0 ≤ (innerSL ℝ a ∘ g) y := by
    rw [Function.comp_apply,innerSL_apply_apply,← he' hy]
    exact hn y
  have hr := pos_of_mem_ball hx
  have h := ht.le_three_pow_mul_of_nonneg hn' hx (mem_ball_self hr)
  have hx' : x ∈ ball (0:X) (4*r) := ball_subset_ball (by linarith) hx
  have hz' : (0:X) ∈ ball 0 (4*r) := mem_ball_self (by positivity)
  simpa only [Function.comp_apply,innerSL_apply_apply,← he' hx',← he' hz',hz,
    inner_zero_right,mul_zero] using h

/-- Two nonnegative rays of centered configurations cannot support a
nontrivial entire continuous minimizer through the vertex. Project a
single minimizing sheet to a nonnegative harmonic scalar function, then
apply Harnack with one point at the vertex. -/
theorem dls_two_ray_rigidity [NeZero Q] (hf : Continuous f) (hz : f 0 = o)
    (hmin : ∀ r : ℝ, IsDirMinimizing ⟨ball (0:X) r,isOpen_ball⟩ f)
    (hx : f x = A) (hB : sheetBarycenter B' = 0)
    (h : ∀ y, (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t A) ∨
      (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t B')) :
    A = o := by
  by_contra hA
  obtain ⟨a,ha,ha'⟩ := choose_nonzero_sheet hA
  obtain ⟨b,hb,hb'⟩ := choose_nonnegative_sheet a hB
  obtain ⟨D,hD⟩ := split_singleton ha
  obtain ⟨F,hF⟩ := split_singleton hb
  let r := dist x 0 + 1
  have hx' : x ∈ ball (0:X) r := mem_ball.mpr (lt_add_one _)
  have hc : 1 + (Q-1) = Q := by have := NeZero.pos Q; omega
  obtain ⟨G,hG,hGA,hG',hm⟩ := (hmin (4*r)).two_ray_factor
    (IsDLSLipschitzDomain.ball 0 _) isBounded_ball hc hA hD hF h
  have hn (y : X) : 0 ≤ ⟪a,dlsOne ((G ∘ f) y)⟫ := by
    rcases hG' y with ⟨t,ht,he⟩|⟨t,ht,he⟩
    · rw [Function.comp_apply,he,one_dilate,real_inner_smul_right]
      exact mul_nonneg ht real_inner_self_nonneg
    · rw [Function.comp_apply,he,one_dilate,real_inner_smul_right]
      exact mul_nonneg ht hb'
  have h0 : dlsOne ((G ∘ f) 0) = 0 := by
    rw [Function.comp_apply,hz,← dls_dilate_at_zero A,hGA _ le_rfl,one_dilate,zero_smul]
  have h1 := one_harnack (hG.comp hf) a hm hn hx' h0
  have hp := hGA 1 zero_le_one
  rw [dilate_one,dilate_one] at hp
  rw [Function.comp_apply,hx,hp,dlsOne,dls_singleton_value,real_inner_self_eq_norm_sq] at h1
  exact (sq_pos_of_pos (norm_pos_iff.mpr ha')).not_ge h1

end LeanGeometry.QValued
