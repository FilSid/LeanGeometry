module

public import LeanGeometry.GMT.QValued.DLSRollMatching
import LeanGeometry.GMT.QValued.DLSJoin
import LeanGeometry.GMT.QValued.DLSRadialEnergy
import LeanGeometry.GMT.QValued.DLSScalarLocality
import LeanGeometry.GMT.QValued.DLSLipschitzTest

/-! # Energy comparison by countably many local contractions -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {m n P K Q N : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "Z" => Sym Y K
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
variable {ξ : Sym (Source n) K → Source N} {C : ℝ≥0}

private theorem extend_probe {s : Set X} {u : X → Sym (Source N) P} {v : X → Sym Y Q}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (v x) (v y) ≤ C * dist (u x) (u y))
    (T : Sym Y Q) :
    ∃ φ : Sym (Source N) P → ℝ, LipschitzWith C φ ∧
      ∀ x ∈ s, φ (u x) = matchingDist (v x) T := by
  classical
  let F (z : Sym (Source N) P) :=
    if hz : z ∈ u '' s then dist (v hz.choose) T else 0
  have he (x : X) (hx : x ∈ s) : F (u x) = dist (v x) T := by
    have hz : u x ∈ u '' s := mem_image_of_mem u hx
    unfold F
    rw [dite_eq_left hz]
    have hl := h _ hz.choose_spec.1 _ hx
    rw [hz.choose_spec.2,dist_self,mul_zero] at hl
    rw [dist_le_zero.mp hl]
  have hl : LipschitzOnWith C F (u '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [he x hx,he y hy]
    exact (dist_dist_dist_le_left _ _ _).trans (h x hx y hy)
  obtain ⟨φ,hφ,he'⟩ := hl.extend_real
  exact ⟨φ,hφ,fun x hx => (he' (mem_image_of_mem u hx)).symm.trans (he x hx)⟩

theorem dls_energy_le_of_piecewise_short {ι : Type*} [Countable ι]
    {u : X → Sym (Source N) P} {v : X → Sym Y Q} {E : ℝ}
    (hu : HasDirichletEnergy 𝔹 u E)
    (h : ∀ x y, dist (v x) (v y) ≤ C * dist (u x) (u y))
    (s : ι → Set X) (hcover : ∀ x, ∃ k, x ∈ s k)
    (hshort : ∀ k, ∀ x ∈ s k, ∀ y ∈ s k, dist (v x) (v y) ≤ dist (u x) (u y)) :
    ∃ e, HasDirichletEnergy 𝔹 v e ∧ e ≤ E := by
  obtain ⟨_,b,hb,hE⟩ := hu
  have hv : IsSobolevBound 𝒟 2 v b := by
    refine ⟨hb.1.1,fun T => ?_⟩
    obtain ⟨φ,hφ,he⟩ := extend_probe (s:=univ) (u:=u) (v:=v) (C:=C)
      (fun x _ y _ => h x y) T
    have h₀ := hb.1.lipschitz_test (Ω:=𝒟) one_le_two isBounded_ball hφ
    simp only [he _ (mem_univ _)] at h₀
    have h₁ (k : ι) := extend_probe (s:=s k) (u:=u) (v:=v) (C:=1)
      (fun x hx y hy => by rw [NNReal.coe_one,one_mul]; exact hshort k x hx y hy) T
    choose ψ hψ he' using h₁
    apply h₀.of_countable_coincidence (Ω:=𝒟) (w:=fun k x => ψ k (u x))
      isBounded_ball one_le_two
    · intro k
      simpa only [NNReal.coe_one,one_mul] using
        hb.1.lipschitz_test (Ω:=𝒟) one_le_two isBounded_ball (hψ k)
    filter_upwards with x
    obtain ⟨k,hk⟩ := hcover x
    exact ⟨k,(he' k x hk).symm⟩
  obtain ⟨e,he,_⟩ := (hv.memMetric one_le_two).existsUnique_dirichletEnergy
    isOpen_ball isBounded_ball
  exact ⟨e,he,(he.le_bound_integral hv).trans_eq hE.symm⟩

variable [NeZero P] {ζ a : Source 2 → Sym (Source n) K}

@[expose] def dlsEncodedRoll (P : ℕ) (ξ : Z → Source N) (ζ : X → Z) :=
  rollDisk P ((ξ ∘ ζ) ∘ dlsPlane) ∘ dlsPlane.symm

private def blocks (P : ℕ) (ζ : X → Z) (x : X) (i : Fin P) := ζ (dlsRootPoint i x)

private theorem encoded_labels (P : ℕ) [NeZero P] (ξ : Z → Source N) (ζ : X → Z) (x : X) :
    dlsEncodedRoll P ξ ζ x = forgetLabels (dlsBlockVector ξ (blocks P ζ x)) :=
  by
    apply Subtype.ext
    exact (rollDisk_cpow_labels (NeZero.pos P) ((ξ ∘ ζ) ∘ dlsPlane) (dlsPlane.symm x)).symm

theorem dlsRoll_dist_le (h : P*K=Q) (hc : ∀ u v, dist u v ≤ C * dist (ξ u) (ξ v)) (x y : X) :
    dist (dlsRoll h ζ x) (dlsRoll h a y) ≤
      C * dist (dlsEncodedRoll P ξ ζ x) (dlsEncodedRoll P ξ a y) := by
  rw [encoded_labels,encoded_labels]
  exact dls_match_encoded_blocks (a:=blocks P ζ x) (b:=blocks P a y)
    (dlsRoll_cpow_val h (NeZero.pos _) _ _) (dlsRoll_cpow_val h (NeZero.pos _) _ _) hc

theorem dlsRoll_le_encoded (h : P*K=Q) (hc : ∀ u v, dist u v ≤ C * dist (ξ u) (ξ v))
    (hloc : ∀ u, ∃ δ > (0:ℝ), ∀ v, dist u v < δ → dist (ξ u) (ξ v) = dist u v)
    {E : ℝ} (he : HasDirichletEnergy 𝔹 (dlsEncodedRoll P ξ ζ) E) :
    ∃ e, HasDirichletEnergy 𝔹 (dlsRoll h ζ) e ∧ e ≤ E := by
  obtain ⟨U,hU,hs⟩ := dls_block_cover P hloc
  refine dls_energy_le_of_piecewise_short (C:=C) he (dlsRoll_dist_le h hc)
    (fun k => blocks P ζ ⁻¹' U k) (fun x => hU _) ?_
  intro k x hx y hy
  rw [encoded_labels,encoded_labels]
  exact hs k (blocks P ζ x) hx (blocks P ζ y) hy Q _ _
    (dlsRoll_cpow_val h (NeZero.pos _) _ _) (dlsRoll_cpow_val h (NeZero.pos _) _ _)

end LeanGeometry.QValued
