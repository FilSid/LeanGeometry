module

public import LeanGeometry.GMT.QValued.DLSSingularSplit
public import LeanGeometry.GMT.QValued.DLSHarmonicAnalytic
public import LeanGeometry.GMT.QValued.DLSIsolatedBlocks
import LeanGeometry.GMT.QValued.DLSIntervalRigidity

/-!
# DLS (3.61), regularity and the number of support points

On a regular neighborhood the equivalence relation of coincident labels
is fixed. Conversely a locally constant sheet count is inherited by both
separated factors, since neither count can decrease near the given point.
The full-multiplicity case uses harmonicity of the barycenter.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {U : Set (Source m)}
  {f : Source m → Sym (Source n) Q} {x : Source m}
local notation "X" => Source m
local notation "Y" => Source n
local notation "Z" => Sym Y Q

private theorem support_le {W : Type*} {A B : Sym W Q} {u v : Fin Q → W}
    (hu : (List.ofFn u : Multiset W) = A.val) (hv : (List.ofFn v : Multiset W) = B.val)
    (h : ∀ i j, v i = v j → u i = u j) :
    dlsSupportCard A ≤ dlsSupportCard B := by
  classical
  have hm (a : W) (ha : a ∈ A.val.toFinset) : ∃ i, u i = a := by
    have h' := Multiset.mem_toFinset.mp ha
    rw [← hu,Multiset.mem_coe,List.mem_ofFn] at h'
    exact h'
  let φ (a : A.val.toFinset) : B.val.toFinset :=
    ⟨v (hm a.val a.property).choose,by
      rw [Multiset.mem_toFinset,← hv,Multiset.mem_coe,List.mem_ofFn]
      exact ⟨_,rfl⟩⟩
  refine Finset.card_le_card_of_injective (f:=φ) ?_
  intro a b he
  apply Subtype.ext
  exact (hm a.val a.property).choose_spec.symm.trans
    ((h _ _ (congrArg Subtype.val he)).trans (hm b.val b.property).choose_spec)

/-- The number of support points depends only on the equivalence
relation on the labels induced by equality of values. -/
theorem dlsSupportCard_eq_of_labels {A B : Z} {u v : Fin Q → Y}
    (hu : (List.ofFn u : Multiset Y) = A.val) (hv : (List.ofFn v : Multiset Y) = B.val)
    (h : ∀ i j, u i = u j ↔ v i = v j) :
    dlsSupportCard A = dlsSupportCard B :=
  le_antisymm (support_le hu hv (fun i j => (h i j).mpr))
    (support_le hv hu (fun i j => (h i j).mp))

/-- Centering by the sheet average preserves the support count. -/
theorem dlsSupportCard_centered (T : Z) :
    dlsSupportCard (centeredSheets T) = dlsSupportCard T := by
  have h : (List.ofFn (fun i => sheets T i - sheetBarycenter T) : Multiset Y) =
      (centeredSheets T).val := by
    change _ = Multiset.map (· - sheetBarycenter T) T.val
    rw [← ofFn_sheets T,Multiset.map_coe,List.map_ofFn]
    rfl
  exact dlsSupportCard_eq_of_labels h (ofFn_sheets T) (fun _ _ => sub_left_inj)

/-- A regular point of a continuous representative has locally constant
support count. This direction does not require minimality. -/
theorem IsDLSRegularAt.support_locally_constant (h : IsDLSRegularAt U f x)
    (hc : ContinuousOn f U) : ∀ᶠ y in 𝓝 x, dlsSupportCard (f y) = dlsSupportCard (f x) := by
  obtain ⟨W,hW,hx,_,u,_,he,hd⟩ := h.labels hc
  filter_upwards [hW.mem_nhds hx] with y hy
  apply dlsSupportCard_eq_of_labels (he y hy) (he x hx)
  intro i j
  rcases hd i j with h|h
  · exact iff_of_true (h hy) (h hx)
  exact iff_of_false (h y hy) (h x hx)

private theorem support_lower {r : ℝ} (hr : 0 < r) (hc : ContinuousOn f (ball x r)) :
    ∀ᶠ y in 𝓝 x, dlsSupportCard (f x) ≤ dlsSupportCard (f y) := by
  rcases Nat.eq_zero_or_pos (dlsSupportCard (f x)) with h|h
  · exact Eventually.of_forall fun _ => h.le.trans (Nat.zero_le _)
  have hl := dls_sigma_lowerSemicontinuousOn hc x (mem_ball_self hr)
    (dlsSupportCard (f x) - 1) (Nat.sub_lt h one_pos)
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds x hr)] at hl
  exact hl.mono fun y h' => by
    change dlsSupportCard (f x) - 1 < dlsSupportCard (f y) at h'
    omega

variable [NeZero m] [hQ : NeZero Q]

/-- Every point of locally constant support count of a continuous
minimizer is regular, by strong induction on Q. -/
theorem IsDirMinimizing.regular_of_support_locally_constant
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X))
    (h : ∀ᶠ y in 𝓝 x, dlsSupportCard (f y) = dlsSupportCard (f x)) :
    IsDLSRegularAt Ω f x := by
  induction Q using Nat.strong_induction_on generalizing Ω hQ with
  | ind Q ih =>
    by_cases hn : x ∈ dlsFullMultiplicity Ω f
    · have hσ := (dls_mem_fullMultiplicity_iff.mp hn).2
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (Ω.isOpen.mem_nhds hx) h)
      have hs' : ball x r ⊆ (Ω : Set X) := fun _ hy => (hs hy).1
      have hall (y : X) (hy : y ∈ ball x r) :
          f y = Sym.replicate Q ((sheetBarycenter ∘ f) y) := by
        have hle : dlsSupportCard (f y) ≤ 1 := ((hs hy).2 : _ = _).trans_le hσ
        obtain ⟨z,hz⟩ := (dlsSupportCard_le_one_iff _).mp hle
        rw [Function.comp_apply,hz,sheetBarycenter_replicate]
      have hh := dls_singularSet_replicate_eq_empty isOpen_ball
        ((hmin.harmonic_barycenter hc).mono hs') hall
      apply IsDLSRegularAt.mono _ hs'
      by_contra hr'
      exact (show x ∉ dlsSingularSet (ball x r) f by rw [hh]; exact notMem_empty _)
        ⟨mem_ball_self hr,hr'⟩
    obtain ⟨r,hr,hs,K,L,hK,hL,hk,u,v,cu,cv,hu,hv,he,hd⟩ := hmin.local_split hc hx hn
    let : NeZero K := ⟨hK.ne'⟩
    let : NeZero L := ⟨hL.ne'⟩
    have hsum (y) (hy : y ∈ ball x r) := dlsSupportCard_add (he y hy) (hd y hy)
    have hl : ∀ᶠ y in 𝓝 x, dlsSupportCard (u y) = dlsSupportCard (u x) ∧
        dlsSupportCard (v y) = dlsSupportCard (v x) := by
      filter_upwards [ball_mem_nhds x hr,h,support_lower hr cu,support_lower hr cv]
        with y hy hy' h₁ h₂
      rw [hsum _ hy,hsum _ (mem_ball_self hr)] at hy'
      omega
    have hu' := ih K (by omega) hu cu (mem_ball_self hr) (hl.mono fun _ h => h.1)
    have hv' := ih L (by omega) hv cv (mem_ball_self hr) (hl.mono fun _ h => h.2)
    exact (hu'.join hv' cu cv hk he hd).mono hs

/-- Pointwise version of (3.61) for the continuous representative. -/
theorem IsDirMinimizing.regular_iff_support_locally_constant
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X)) :
    IsDLSRegularAt Ω f x ↔ ∀ᶠ y in 𝓝 x, dlsSupportCard (f y) = dlsSupportCard (f x) :=
  ⟨fun h => h.support_locally_constant hc,hmin.regular_of_support_locally_constant hc hx⟩

/-- DLS (3.61). The singular set consists exactly of the interior
points where the integer-valued support count is discontinuous. -/
theorem dls_formula_3_61 (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    dlsSingularSet Ω f = {x | x ∈ (Ω : Set X) ∧
      ¬ ContinuousAt (fun y => dlsSupportCard (f y)) x} := by
  ext x
  refine and_congr_right fun hx => not_congr ?_
  rw [hmin.regular_iff_support_locally_constant hc hx,ContinuousAt,nhds_discrete ℕ,tendsto_pure]

end LeanGeometry.QValued
