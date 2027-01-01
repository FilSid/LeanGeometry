module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smooth cutoffs on an orbit chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- A cutoff on the orbit space with smooth lift, equal to one near the given
orbit and vanishing outside a compact subset of the prescribed neighborhood. -/
theorem exists_contDiff_cutoff_proj {z : E} {W : Set Q} (hz : z ∈ C.U)
    (hW : IsOpen W) (hw : C.proj z ∈ W) :
    ∃ (φ : Q → ℝ) (K : Set Q), IsCompact K ∧ K ⊆ C.V ∩ W ∧
      (∀ b, b ∉ K → φ b = 0) ∧ (∀ b, φ b ∈ Icc 0 1) ∧
      (∀ᶠ b in 𝓝 (C.proj z), φ b = 1) ∧ ContDiffOn ℝ ∞ (φ ∘ C.proj) (C.U : Set E) := by
  classical
  let := C.finite
  let := Fintype.ofFinite H
  have ho := C.continuousOn_proj.isOpen_inter_preimage C.isOpen_U hW
  obtain ⟨ψ, hs, hr, hone, hc, hu⟩ :=
    (isCompact_singleton (x := z)).exists_contDiff_cutoff_eventuallyEq_one ho
      (singleton_subset_iff.mpr ⟨hz, hw⟩)
  let F (a : E) := 1 - ∏ g : H, (1 - ψ (C.ρ g a))
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_const.sub
    exact contDiff_prod fun g _ ↦ contDiff_const.sub (hs.comp ((C.ρ g).restrictScalars ℝ).contDiff)
  have hb (a : E) : F a ∈ Icc 0 1 := by
    have h (g : H) : ψ (C.ρ g a) ∈ Icc 0 1 := hr (mem_range_self _)
    have hn (g : H) : 0 ≤ 1 - ψ (C.ρ g a) := sub_nonneg.mpr (h g).2
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun g _ ↦ hn g)
      (fun g _ ↦ sub_le_self _ (h g).1)), sub_le_self _ (Finset.prod_nonneg fun g _ ↦ hn g)⟩
  let π := (C.U : Set E).domRestrict C.proj
  have hfac : Function.FactorsThrough ((C.U : Set E).domRestrict F) π := by
    intro a b he
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
      (show C.proj a.val = C.proj b.val from he))
    obtain ⟨k, -, hk⟩ := (C.smul_eq_iff b.val b.property a.val a.property g).mp hg
    change F a.val = F b.val
    rw [← hk]
    apply congrArg (fun r : ℝ ↦ 1 - r)
    refine Fintype.prod_equiv (Equiv.mulRight k) _ _ fun j ↦ ?_
    change 1 - ψ (C.ρ j (C.ρ k b.val)) = 1 - ψ (C.ρ (j * k) b.val)
    rw [map_mul]
    rfl
  let φ := Function.extend π ((C.U : Set E).domRestrict F) (fun _ ↦ 0)
  have he (a : E) (ha : a ∈ C.U) : φ (C.proj a) = F a := hfac.extend_apply _ ⟨a, ha⟩
  let K := C.proj '' tsupport ψ
  have hsub : tsupport ψ ⊆ (C.U : Set E) := fun a ha ↦ (hu ha).1
  have hk : IsCompact K := hc.isCompact.image_of_continuousOn (C.continuousOn_proj.mono hsub)
  have hzero (b : Q) (hb : b ∉ K) : φ b = 0 := by
    by_cases hm : ∃ a, π a = b
    · obtain ⟨a, rfl⟩ := hm
      change φ (C.proj a.val) = 0
      rw [he _ a.property]
      have hg (g : H) : C.proj (C.ρ g a.val) = π a :=
        Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant a.val a.property g).symm⟩)
      have hψ (g : H) : ψ (C.ρ g a.val) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hb ⟨_, h, hg g⟩
      simp [F, hψ]
    · exact Function.extend_apply' _ _ _ hm
  refine ⟨φ, K, hk, ?_, hzero, ?_, ?_, hF.contDiffOn.congr he⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [← C.image_proj]
    exact ⟨mem_image_of_mem _ (hsub ha), (hu ha).2⟩
  · intro b
    by_cases hm : b ∈ K
    · obtain ⟨a, ha, rfl⟩ := hm
      rw [he a (hsub ha)]
      exact hb a
    · rw [hzero b hm]
      exact ⟨le_rfl, zero_le_one⟩
  · let a : (C.U : Set E) := ⟨z, hz⟩
    have h : {y : C.U | ψ y.val = 1} ∈ 𝓝 a :=
      (continuous_subtype_val.tendsto a).eventually (hone z (mem_singleton z))
    filter_upwards [C.isOpenMap_proj.image_mem_nhds h] with b hb'
    obtain ⟨y, hy, rfl⟩ := hb'
    change φ (C.proj y.val) = 1
    rw [he _ y.property]
    have hi : 1 - ψ (C.ρ 1 y.val) = 0 := by
      change ψ y.val = 1 at hy
      rw [map_one]
      exact sub_eq_zero.mpr hy.symm
    unfold F
    rw [Finset.prod_eq_zero (Finset.mem_univ 1) hi, sub_zero]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter KAWA MulAction Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {ι : Type*} {x : ι → hw.circleLevel u hgen t}
    (C : ∀ i, hw.CircleQuotientChart u hgen t (x i))

local notation "E" => (Fin (n - 1) → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- A finite family of nonnegative cutoffs subordinate to the charts, with at least
one cutoff equal to one at each orbit. -/
theorem exists_finite_contDiff_cutoff_proj (hc : IsCompact (univ : Set Q))
    (hv : ∀ q : Q, ∃ i, q ∈ (C i).V) :
    ∃ (s : Finset Q) (a : ↥s → ι) (φ : ↥s → Q → ℝ) (K : ↥s → Set Q),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ (C (a i)).V) ∧
      (∀ i q, q ∉ K i → φ i q = 0) ∧ (∀ i q, 0 ≤ φ i q) ∧
      (∀ q, ∃ i, φ i q = 1) ∧
      (∀ i, ContDiffOn ℝ ∞ (φ i ∘ (C (a i)).proj) ((C (a i)).U : Set E)) := by
  classical
  have h (q : Q) : ∃ (j : ι) (ψ : Q → ℝ) (L : Set Q),
      IsCompact L ∧ L ⊆ (C j).V ∧ (∀ b, b ∉ L → ψ b = 0) ∧
      (∀ b, 0 ≤ ψ b) ∧ (∀ᶠ b in 𝓝 q, ψ b = 1) ∧
      ContDiffOn ℝ ∞ (ψ ∘ (C j).proj) ((C j).U : Set E) := by
    obtain ⟨j, hj⟩ := hv q
    have hm : q ∈ (C j).proj '' ((C j).U : Set E) := (C j).image_proj.symm ▸ hj
    obtain ⟨z, hz, rfl⟩ := hm
    obtain ⟨ψ, L, hk, hsub, hzero, hr, hone, hs⟩ :=
      (C j).exists_contDiff_cutoff_proj hz (C j).isOpen_V hj
    exact ⟨j, ψ, L, hk, hsub.trans inter_subset_left, hzero, fun b ↦ (hr b).1, hone, hs⟩
  choose j ψ L hk hsub hzero hn hone hs using h
  let W (q : Q) := interior {b | ψ q b = 1}
  obtain ⟨s, hcov⟩ := hc.elim_finite_subcover W (fun _ ↦ isOpen_interior)
    (fun q _ ↦ mem_iUnion.mpr ⟨q, mem_interior_iff_mem_nhds.mpr (hone q)⟩)
  refine ⟨s, fun i ↦ j i.val, fun i ↦ ψ i.val, fun i ↦ L i.val, fun i ↦ hk i.val,
    fun i ↦ hsub i.val, fun i ↦ hzero i.val, fun i ↦ hn i.val, ?_, fun i ↦ hs i.val⟩
  intro q
  obtain ⟨b, hb, hq⟩ := mem_iUnion₂.mp (hcov (mem_univ q))
  exact ⟨⟨b, hb⟩, interior_subset hq⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
