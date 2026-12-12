module

public import LeanGeometry.GMT.QValued.DLSRegularSupport
public import LeanGeometry.GMT.QValued.DLSComplexWeak
import LeanGeometry.GMT.QValued.DLSInteriorRegularity
import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
import LeanGeometry.GMT.QValued.DLSBlowup

/-!
# DLS Theorem 0.12, induction from the centered collapsed case

The induction step at a fully collapsed point needs the result for smaller
multiplicities on the unit disk only. Away from collapse, use the exact
support-count formula for the two separated minimizing factors.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {Ω : Opens (Source 2)} {f : Source 2 → Sym (Source n) Q} {x : Source 2}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "Z" => Sym Y Q

/-- The centered step in the proof of Theorem 0.12. -/
@[expose] def DLSIsolatedCenteredStep (n Q : ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ {U : Opens X} {v : X → Sym (Source n) q} {x : X},
    IsDLSCenteredMinimizer U v → x ∈ (U : Set X) → v x = Sym.replicate q 0 →
    (∀ (K : ℕ) [NeZero K], K < q → ∀ (u : X → Sym (Source n) K),
      IsDirMinimizing (dlsUnitBall X) u → ContinuousOn u (ball 0 1) →
      ∀ᶠ z in 𝓝[≠] (0:X), ∀ᶠ w in 𝓝 z, dlsSupportCard (u w) = dlsSupportCard (u z)) →
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (v w) = dlsSupportCard (v z)

private theorem collapsed_case {q : ℕ} [NeZero q] {v : X → Sym Y q}
    (hstep : DLSIsolatedCenteredStep n Q) (hq : q ≤ Q)
    (hmin : IsDirMinimizing Ω v) (hc : ContinuousOn v Ω)
    (hx : x ∈ dlsFullMultiplicity Ω v)
    (ih : ∀ (K : ℕ) [NeZero K], K < q → ∀ (u : X → Sym Y K),
      IsDirMinimizing (dlsUnitBall X) u → ContinuousOn u (ball 0 1) →
      ∀ᶠ z in 𝓝[≠] (0:X), ∀ᶠ w in 𝓝 z, dlsSupportCard (u w) = dlsSupportCard (u z)) :
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (v w) = dlsSupportCard (v z) := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx.1
  have hu := hmin.mono_bounded (U:=⟨ball x r,isOpen_ball⟩) isBounded_ball hs
  rcases dls_full_multiplicity_reduction (convex_ball x r).isPreconnected hu (hc.mono hs) with
    ⟨ζ,hζ,hv⟩|⟨_,_,ht⟩
  · have he := dls_singularSet_replicate_eq_empty isOpen_ball hζ hv
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with z hz
    have hreg : IsDLSRegularAt (ball x r) v z := by
      by_contra hn
      exact (show z ∉ dlsSingularSet (ball x r) v by rw [he]; exact notMem_empty _)
        ⟨hz,hn⟩
    exact hreg.support_locally_constant (hc.mono hs)
  have hz : (centeredSheets ∘ v) x = Sym.replicate q 0 :=
    (centeredSheets_eq_zero_iff (v x)).mpr hx.2
  simpa only [Function.comp_apply,dlsSupportCard_centered] using
    hstep q hq ht (mem_ball_self hr) hz ih

/-- On a punctured neighborhood of *any* point the support count is
locally constant. The domain need not be connected or bounded. -/
theorem dls_isolated_support_of_centered [NeZero Q] (hstep : DLSIsolatedCenteredStep n Q)
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) (hx : x ∈ (Ω : Set X)) :
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, dlsSupportCard (f w) = dlsSupportCard (f z) := by
  suffices ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ {U : Opens X} {v : X → Sym Y q} {y : X},
      IsDirMinimizing U v → ContinuousOn v U → y ∈ (U : Set X) →
      ∀ᶠ z in 𝓝[≠] y, ∀ᶠ w in 𝓝 z, dlsSupportCard (v w) = dlsSupportCard (v z) from
    this Q le_rfl hmin hc hx
  intro q hq
  induction q using Nat.strong_induction_on generalizing hq with
  | ind q ih =>
    intro hq' U v y hv cv hy
    by_cases h : y ∈ dlsFullMultiplicity U v
    · apply collapsed_case hstep hq' hv cv h
      intro k _ hk u hu cu
      exact ih k hk (hk.le.trans hq') hu cu (mem_ball_self one_pos)
    obtain ⟨r,hr,_,K,L,hK,hL,hkl,u,w,cu,cw,hu,hw,he,hd⟩ := hv.local_split cv hy h
    let : NeZero K := ⟨hK.ne'⟩
    let : NeZero L := ⟨hL.ne'⟩
    have h₁ := ih K (by omega) (by omega) hu cu (mem_ball_self hr)
    have h₂ := ih L (by omega) (by omega) hw cw (mem_ball_self hr)
    have hs (t) (ht : t ∈ ball y r) := dlsSupportCard_add (he t ht) (hd t ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hr),h₁,h₂] with z hz h₁' h₂'
    filter_upwards [isOpen_ball.mem_nhds hz,h₁',h₂'] with t ht h₃ h₄
    rw [hs t ht,hs z hz,h₃,h₄]

/-- Induction for Theorem 0.12. The final assertion applies to arbitrary
Sobolev representatives and includes finiteness on compact subsets. -/
theorem dls_theorem_0_12_of_centered [NeZero n] [NeZero Q]
    (hstep : DLSIsolatedCenteredStep n Q) (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsSingularSet Ω f) ∧
    IsDiscrete (dlsSingularSet Ω f) ∧ dimH (dlsSingularSet Ω f) = 0 ∧
    ∀ K : Set X, IsCompact K → K ⊆ (Ω : Set X) → (K ∩ dlsSingularSet Ω f).Finite := by
  obtain ⟨_,_,h⟩ := dls_theorem_0_9_fixed_target 2 n Q le_rfl
  obtain ⟨he,hc,_⟩ := h hmin
  rw [dlsSingularSet_congr he]
  refine ⟨dls_singularSet_relatively_closed _ _,dls_locally_finite_of_eventually
    (U:=(Ω : Set X)) (fun _ h => h.1) ?_⟩
  intro x hx
  have hm := hmin.congr_ae he
  filter_upwards [dls_isolated_support_of_centered hstep hm hc hx] with y hy
  exact fun h' => h'.2 (hm.regular_of_support_locally_constant hc h'.1 hy)

end LeanGeometry.QValued
