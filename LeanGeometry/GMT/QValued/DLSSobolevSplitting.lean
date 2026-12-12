module

public import LeanGeometry.GMT.QValued.DLSJoinTrace
public import LeanGeometry.GMT.QValued.DLSSplitEnergy
public import LeanGeometry.GMT.QValued.DLSBallSplitting
import LeanGeometry.GMT.QValued.DLSMaximumPrinciple

/-! # Decomposition of Dirichlet minimizers

DLS, Proposition 3.6, pp. 36–37. The two lower multiplicities are
positive for Q ≥ 2. The comparison with a competitor for one factor
uses only the upper bound for the energy of an unordered union. The
competitor need not lie in either of the separated clusters.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory TopologicalSpace Filter Set Metric Bornology
open scoped ENNReal
attribute [local instance] matchingMetric
variable {n Q K L : ℕ} {Ω : Opens (Source (n+1))}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f a : Source (n+1) → Sym E Q}
  {G : Sym E Q → Sym E K} {H : Sym E Q → Sym E L}
local notation "X" => Source (n+1)
local notation "μ" => volume.restrict (Ω : Set X)
local notation "ν" => dlsBoundaryMeasure Ω

/-- If two short factors reconstruct the boundary data, both are
minimizers and their energies add up to the energy of the minimizer. -/
theorem IsDirMinimizing.short_reconstruction (hf : IsDirMinimizing Ω f)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (ha : HasSobolevTrace Ω f a) {R : Sym E K → Sym E L → Sym E Q}
    (hR : ∀ A B A' B', matchingDist (R A B) (R A' B') ^ 2 ≤
      matchingDist A A' ^ 2 + matchingDist B B' ^ 2)
    (hs : ∀ A B, matchingDist (G A) (G B)^2 +
      matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2)
    (he : ∀ᵐ x ∂ν, R (G (a x)) (H (a x)) = a x) :
    IsDirMinimizing Ω (G ∘ f) ∧ IsDirMinimizing Ω (H ∘ f) ∧
      ∃ D₁ D₂, HasDirichletEnergy Ω (G ∘ f) D₁ ∧ HasDirichletEnergy Ω (H ∘ f) D₂ ∧
        HasDirichletEnergy Ω f (D₁ + D₂) := by
  obtain ⟨D,hD,hmin⟩ := hf
  obtain ⟨D₁,D₂,h₁,h₂,hle⟩ := hD.short_pair (Ω := Ω) hb hs
  obtain ⟨hG,hH⟩ := dls_short_factors hs
  have ha₁ := ha.short_comp hΩ hb hD.1 hG
  have ha₂ := ha.short_comp hΩ hb hD.1 hH
  have hu := (hΩ.minimizing_iff hb hD ha).mp ⟨D,hD,hmin⟩
  have compare {g : X → Sym E K} {h : X → Sym E L} {e₁ e₂ : ℝ}
      (hg : HasDirichletEnergy Ω g e₁) (hh : HasDirichletEnergy Ω h e₂)
      (hu₁ : HasSobolevTrace Ω g (G ∘ a)) (hu₂ : HasSobolevTrace Ω h (H ∘ a)) :
      D ≤ e₁ + e₂ := by
    obtain ⟨e,hv,he'⟩ := hg.short_binary_le (Ω := Ω) hh hb hR
    exact (hu _ _ _ hv (hu₁.short_binary hu₂ hΩ hb hg.1 hh.1 hR) he).trans he'
  have heq := le_antisymm (compare h₁ h₂ ha₁ ha₂) hle
  refine ⟨(hΩ.minimizing_iff hb h₁ ha₁).mpr ?_, (hΩ.minimizing_iff hb h₂ ha₂).mpr ?_,
    D₁,D₂,h₁,h₂,heq ▸ hD⟩
  · intro v b e hv ht he'
    have h := compare hv h₂ (ht.congr_boundary he') ha₂
    linarith
  · intro v b e hv ht he'
    have h := compare h₁ hv ha₁ (ht.congr_boundary he')
    linarith

/-- If two short factors reconstruct the boundary data, both are
minimizers and their energies add up to the energy of the minimizer. -/
theorem IsDirMinimizing.short_factors (hf : IsDirMinimizing Ω f)
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    (ha : HasSobolevTrace Ω f a) (hc : K + L = Q)
    (hs : ∀ A B, matchingDist (G A) (G B)^2 +
      matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2)
    (he : ∀ᵐ x ∂ν, (G (a x)).val + (H (a x)).val = (a x).val) :
    IsDirMinimizing Ω (G ∘ f) ∧ IsDirMinimizing Ω (H ∘ f) ∧
      ∃ D₁ D₂, HasDirichletEnergy Ω (G ∘ f) D₁ ∧ HasDirichletEnergy Ω (H ∘ f) D₂ ∧
        HasDirichletEnergy Ω f (D₁ + D₂) :=
  hf.short_reconstruction hΩ hb ha (R := dlsJoin hc)
    (fun A B A' B' => matchingDist_sq_le_add
      (dlsJoin_val hc A B).symm (dlsJoin_val hc A' B').symm) hs
    (he.mono fun _ hx => Subtype.ext hx)

/-- An isometric decomposition with a short left inverse preserves
minimality in both directions. Each component can be varied separately. -/
theorem dls_minimizing_iff_factors
    (hΩ : IsDLSLipschitzDomain Ω) (hb : IsBounded (Ω : Set X))
    {R : Sym E K → Sym E L → Sym E Q}
    (hR : ∀ A B A' B', matchingDist (R A B) (R A' B') ^ 2 ≤
      matchingDist A A' ^ 2 + matchingDist B B' ^ 2)
    (hs : ∀ A B, matchingDist (G A) (G B)^2 +
      matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2)
    (he : ∀ T, R (G T) (H T) = T) :
    IsDirMinimizing Ω f ↔ IsDirMinimizing Ω (G ∘ f) ∧ IsDirMinimizing Ω (H ∘ f) := by
  constructor
  · intro hf
    obtain ⟨a,ha,_⟩ := hΩ.trace_exists hb hf.choose_spec.1.1
    obtain ⟨h₁,h₂,_⟩ := hf.short_reconstruction hΩ hb ha hR hs
      (Eventually.of_forall fun x => he (a x))
    exact ⟨h₁,h₂⟩
  rintro ⟨hg,hh⟩
  have h₁ := hg.choose_spec.1
  have h₂ := hh.choose_spec.1
  obtain ⟨D,hD,hle⟩ := h₁.short_binary_le (Ω := Ω) h₂ hb hR
  have heq : (fun x => R ((G ∘ f) x) ((H ∘ f) x)) = f := funext fun x => he _
  rw [heq] at hD
  obtain ⟨a,ha,_⟩ := hΩ.trace_exists hb hD.1
  obtain ⟨hG,hH⟩ := dls_short_factors hs
  apply (hΩ.minimizing_iff hb hD ha).mpr
  intro v b e hv ht hba
  obtain ⟨e₁,e₂,hv₁,hv₂,hsum⟩ := hv.short_pair (Ω := Ω) hb hs
  have hv' := ht.congr_boundary hba
  have hc₁ := (hΩ.minimizing_iff hb h₁ (ha.short_comp hΩ hb hD.1 hG)).mp hg
    _ _ _ hv₁ (hv'.short_comp hΩ hb hv.1 hG) EventuallyEq.rfl
  have hc₂ := (hΩ.minimizing_iff hb h₂ (ha.short_comp hΩ hb hD.1 hH)).mp hh
    _ _ _ hv₂ (hv'.short_comp hΩ hb hv.1 hH) EventuallyEq.rfl
  exact hle.trans ((add_le_add hc₁ hc₂).trans hsum)

/-- **DLS Proposition 3.6** with the constant of §3.2.2. The two
positive multiplicities add to Q. Both the a.e. multiset identity
and equality of the three Dirichlet integrals are included. -/
theorem dls_proposition_3_6 (hQ : 1 < Q) (hΩ : IsDLSLipschitzDomain Ω)
    (hb : IsBounded (Ω : Set X)) (hf : IsDirMinimizing Ω f) (ha : HasSobolevTrace Ω f a)
    (T : Sym E Q) (hmax : ∀ᵐ x ∂ν,
      matchingDist (a x) T ≤ dlsDecompositionConstant Q * Metric.diam {z | z ∈ T}) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ K + L = Q ∧
      ∃ (g : X → Sym E K) (h : X → Sym E L),
        IsDirMinimizing Ω g ∧ IsDirMinimizing Ω h ∧
        (∀ᵐ x ∂μ, (g x).val + (h x).val = (f x).val) ∧
        ∃ D₁ D₂, HasDirichletEnergy Ω g D₁ ∧ HasDirichletEnergy Ω h D₂ ∧
          HasDirichletEnergy Ω f (D₁ + D₂) := by
  by_cases ht : dlsSeparation T < ⊤
  · obtain ⟨S,r,hr,hsep,hball⟩ := dls_decomposition_radius T ht
    have hs := (ofReal_lt_dlsSeparation_iff S).mpr
      (fun _ hu _ hv hne => hsep.trans_le (hirschSeparation_le_dist hu hv hne))
    have ha' := hmax.mono fun _ hx => hball _ hx
    have hf' := dls_proposition_3_5 hΩ hb hf ha hr.le hs ha'
    obtain ⟨θ,hbound,hfix,hshort,_⟩ := dls_lemma_3_7_corrected hr.le S
      (fun _ hu _ hv hne => hsep.trans_le (hirschSeparation_le_dist hu hv hne))
    obtain ⟨K,L,hK,hL,hc,G,H,hval,_,hsq⟩ := dls_small_ball_splitting S hr.le hsep θ hbound
    have he (A : Sym E Q) (hA : matchingDist A S ≤ r) :
        (G A).val + (H A).val = A.val := by rw [hval,hfix A hA]
    have hs' (A B : Sym E Q) : matchingDist (G A) (G B)^2 +
        matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2 := by
      rw [← hsq]
      exact pow_le_pow_left₀ (dist_nonneg (x := θ A) (y := θ B)) (hshort A B) 2
    obtain ⟨hg,hh,hd⟩ := hf.short_factors hΩ hb ha hc hs' (ha'.mono fun _ hx => he _ hx)
    exact ⟨K,L,hK,hL,hc,_,_,hg,hh,hf'.mono fun _ hx => he _ hx,hd⟩
  · have hs : Set.Subsingleton {x | x ∈ T} :=
      fun _ hu _ hv => by_contra fun hne => ht ((dlsSeparation_lt_top_iff T).mpr
        ⟨_,hu,_,hv,hne⟩)
    rw [Metric.diam_subsingleton hs,mul_zero] at hmax
    have hsep : ENNReal.ofReal (4 * 0) < dlsSeparation T := by
      rw [top_unique (le_of_not_gt ht)]
      exact ENNReal.ofReal_lt_top
    have hf' := dls_proposition_3_5 hΩ hb hf ha le_rfl hsep hmax
    obtain ⟨u,hu⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < T.val.card by rw [T.property]; omega)
    have ht' : T = Sym.replicate Q u := Sym.eq_replicate_iff.mpr (fun _ hv => hs hv hu)
    let G (_ : Sym E Q) := Sym.replicate 1 u
    let H (_ : Sym E Q) := Sym.replicate (Q-1) u
    have hc : 1 + (Q-1) = Q := by omega
    have he (A : Sym E Q) (hA : matchingDist A T ≤ 0) :
        (G A).val + (H A).val = A.val := by
      have heq : A = T := dist_le_zero.mp hA
      simp only [G,H,heq,ht',Sym.val_replicate,← Multiset.replicate_add,hc]
    have hshort (A B : Sym E Q) : matchingDist (G A) (G B)^2 +
        matchingDist (H A) (H B)^2 ≤ matchingDist A B ^ 2 := by
      simp [G,H,matchingDist_self,sq_nonneg]
    obtain ⟨hg,hh,hd⟩ := hf.short_factors hΩ hb ha hc hshort (hmax.mono fun _ hx => he _ hx)
    exact ⟨1,Q-1,by decide,by omega,hc,_,_,hg,hh,hf'.mono fun _ hx => he _ hx,hd⟩

end LeanGeometry.QValued
