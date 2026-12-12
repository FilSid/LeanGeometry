module

public import LeanGeometry.GMT.QValued.DLSTwoRaySplit

/-! # Two-ray splittings of minimizing maps -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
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


theorem IsDirMinimizing.factor_of_join (hf : IsDirMinimizing Ω f)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    {u : X → Sym Y K} {v : X → Sym Y L} (hc : K + L = Q)
    (he : ∀ y, (f y).val = (u y).val + (v y).val) {D D₁ D₂ : ℝ}
    (hD : HasDirichletEnergy Ω f D) (hu : HasDirichletEnergy Ω u D₁)
    (hv : HasDirichletEnergy Ω v D₂) (hle : D₁ + D₂ ≤ D) :
    IsDirMinimizing Ω u := by
  obtain ⟨a,ha,_⟩ := hΩ.trace_exists hb hu.1
  obtain ⟨b,hb',_⟩ := hΩ.trace_exists hb hv.1
  have ht := ha.join hb' hΩ hb hu.1 hv.1 hc
  rw [show (fun y => dlsJoin hc (u y) (v y)) = f from
    funext fun y => Subtype.ext (he y).symm] at ht
  have hmin := (hΩ.minimizing_iff hb hD ht).mp hf
  apply (hΩ.minimizing_iff hb hu ha).mpr
  intro w c e hw ht' he'
  obtain ⟨d,hd,hle'⟩ := hw.join_le (Ω:=Ω) hv hb hc
  have h := hmin _ _ _ hd ((ht'.congr_boundary he').join hb' hΩ hb hw.1 hv.1 hc)
    (EventuallyEq.refl _ _)
  linarith

private theorem ray_split {C : Sym Y K} {D : Sym Y L}
    (h : A.val = C.val + D.val) (t : ℝ) :
    (dilate t A).val = (dilate t C).val + (dilate t D).val := by
  change Multiset.map (t • ·) A.val = Multiset.map (t • ·) C.val + Multiset.map (t • ·) D.val
  rw [h,Multiset.map_add]

theorem dls_dilate_at_zero (P : Z) : dilate 0 P = o :=
  dist_eq_zero.mp (by rw [dls_ray_norm P le_rfl, zero_mul])

/-- A splitting prescribed separately on the two rays of a minimizing
map gives a continuous postcomposition minimizing on the same domain.
If the two rays coincide, use the first splitting for both rays. -/
theorem IsDirMinimizing.two_ray_factor (hf : IsDirMinimizing Ω f)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    {C E : Sym Y K} {D F : Sym Y L} (hc : K + L = Q)
    (hA : A ≠ o) (h₁ : A.val = C.val + D.val) (h₂ : B'.val = E.val + F.val)
    (h : ∀ y, (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t A) ∨
      (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t B')) :
    ∃ G : Z → Sym Y K, Continuous G ∧ (∀ t : ℝ, 0 ≤ t → G (dilate t A) = dilate t C) ∧
      (∀ y, (∃ t : ℝ, 0 ≤ t ∧ G (f y) = dilate t C) ∨
        (∃ t : ℝ, 0 ≤ t ∧ G (f y) = dilate t E)) ∧ IsDirMinimizing Ω (G ∘ f) := by
  obtain ⟨G,_,hG,hGA,hGB⟩ := dls_two_ray_extension hA B' C E
  obtain ⟨H,_,hH,hHA,hHB⟩ := dls_two_ray_extension hA B' D F
  have hsplit (y : X) :
      (∃ t : ℝ, 0 ≤ t ∧ f y = dilate t A ∧ G (f y) = dilate t C ∧ H (f y) = dilate t D) ∨
      (B' ≠ o ∧ ∃ t : ℝ, 0 ≤ t ∧ f y = dilate t B' ∧
        G (f y) = dilate t E ∧ H (f y) = dilate t F) := by
    have first {t : ℝ} (ht : 0 ≤ t) (he : f y = dilate t A) :
        ∃ t : ℝ, 0 ≤ t ∧ f y = dilate t A ∧ G (f y) = dilate t C ∧ H (f y) = dilate t D :=
      ⟨t,ht,he,he.symm ▸ hGA t ht,he.symm ▸ hHA t ht⟩
    rcases h y with ⟨t,ht,he⟩|⟨t,ht,he⟩
    · exact .inl (first ht he)
    by_cases hB : B' = dilate (dlsRayScale A B') A
    · apply Or.inl
      exact first (t:=t * dlsRayScale A B') (mul_nonneg ht
        (div_nonneg dist_nonneg dist_nonneg)) (by rw [he,← dilate_mul,← hB])
    have hn : B' ≠ o := by
      rintro rfl
      exact hB (by rw [dlsRayScale,dist_self,zero_div,dls_dilate_at_zero])
    exact .inr ⟨hn,t,ht,he,by rw [he,hGB hB t ht],by rw [he,hHB hB t ht]⟩
  refine ⟨G,hG.continuous,hGA,fun y => ?_,?_⟩
  · rcases hsplit y with ⟨t,ht,_,he,_⟩|⟨_,t,ht,_,he,_⟩
    · exact .inl ⟨t,ht,he⟩
    · exact .inr ⟨t,ht,he⟩
  obtain ⟨_,⟨_,b,hf',_⟩,_⟩ := id hf
  obtain ⟨c,hc'⟩ := (hf'.1.lipschitz_sym hb hG).exists_least_bound Ω.isOpen hb
  obtain ⟨d,hd'⟩ := (hf'.1.lipschitz_sym hb hH).exists_least_bound Ω.isOpen hb
  have hbound (j : Fin (m+1)) : ∀ᵐ y ∂μΩ, (c j y)^2 + (d j y)^2 ≤ (b j y)^2 := by
    have hl := dls_ray_factor_bound hb hf'.1 hc' hd' hA h₁ j
    by_cases hB : B' = o
    · filter_upwards [hl] with y hy
      exact hy ((hsplit y).resolve_right fun hy' => hy'.1 hB)
    filter_upwards [hl,dls_ray_factor_bound hb hf'.1 hc' hd' hB h₂ j] with y hy hy'
    exact (hsplit y).elim hy (fun h'' => hy' h''.2)
  obtain ⟨_,_,_,hD,hu,hv,hle⟩ := dls_split_energy_of_bound (Ω:=Ω) hf' hc' hd' hbound
  refine hf.factor_of_join hΩ hb hc ?_ hD hu hv hle
  intro y
  simp only [Function.comp_apply]
  rcases hsplit y with ⟨t,_,he,hg,hh⟩|⟨_,t,_,he,hg,hh⟩
  · rw [hg,hh,he,ray_split h₁]
  · rw [hg,hh,he,ray_split h₂]

end LeanGeometry.QValued
