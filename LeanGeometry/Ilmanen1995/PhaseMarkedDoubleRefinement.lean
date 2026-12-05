module

public import LeanGeometry.Ilmanen1995.PeriodicPhaseSeamSubdivision
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Complex.Basic

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set
open scoped ContDiff

local notation "Iclosed" => Icc (0 : ℝ) 1

/-- Two consecutive affine refinements of an integer-phase periodic curve preserve
its closed regular extension once every physical seam is marked in the first
refinement. The case of a normalized arrangement edge followed by a normalized
slit-subdivision edge is the same affine composition. -/
public theorem exists_regular_extension_of_phaseMarked_double_subinterval
    {M : Type*} {ι : Type*} (β : ℝ → M) {N n : ℕ}
    (hPer : Periodic β (N : ℝ)) (hInj : InjOn β (Ioc 0 (N : ℝ)))
    (p : Fin (n+1) → ℝ) (hp : StrictMono p) (hfirst : p 0 = 0)
    (hlast : p (Fin.last n) = (N : ℝ))
    (hMark : ∀ (i : Fin N), β (i.val : ℝ) ∈ range (β ∘ p))
    (j : Fin n) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (C : ι → M → ℂ) (domain : ι → Set M)
    (hPieces : ∀ i : Fin N, ∃ η : ℝ → M,
      (∀ t ∈ Iclosed, β ((i.val : ℝ) + t) = η t) ∧
      ∀ (k : ι) (t : ℝ), t ∈ Iclosed → η t ∈ domain k →
        ContDiffAt ℝ 2 (C k ∘ η) t ∧ deriv (C k ∘ η) t ≠ 0) :
    ∃ η : ℝ → M,
      EqOn η (fun t ↦ β (lineMap (p j.castSucc) (p j.succ) (lineMap u v t))) Iclosed ∧
      ∀ (k : ι) (t : ℝ), t ∈ Iclosed → η t ∈ domain k →
        ContDiffAt ℝ 2 (C k ∘ η) t ∧ deriv (C k ∘ η) t ≠ 0 := by
  let a := p j.castSucc
  let b := p j.succ
  have hab : a < b := hp Fin.castSucc_lt_succ
  obtain ⟨i,hI⟩ := exists_unitPhase_of_marked_periodic_edge β hPer hInj p hp hfirst hlast hMark j
  obtain ⟨η,hη,hReg⟩ := hPieces i
  let μ (t : ℝ) := lineMap a b (lineMap u v t) - (i.val : ℝ)
  have hInner {t : ℝ} (ht : t ∈ Iclosed) : lineMap u v t ∈ Iclosed := by
    have hz := lineMap_mem_segment ℝ u v ht
    rw [segment_eq_Icc huv.le] at hz
    exact ⟨hu.trans hz.1,hz.2.trans hv⟩
  have hμ {t : ℝ} (ht : t ∈ Iclosed) : μ t ∈ Iclosed := by
    have h := lineMap_mem_segment ℝ a b (hInner ht)
    rw [segment_eq_Icc hab.le] at h
    exact ⟨sub_nonneg.mpr (hI h).1,sub_le_iff_le_add'.mpr (hI h).2⟩
  refine ⟨η ∘ μ,?_,?_⟩
  · intro t ht
    exact (periodic_edge_parameter_eq_closed_unitPhase β hab.le hI η hη _ (hInner ht)).symm
  · intro k t ht hj
    let G : ℝ → ℂ := C k ∘ η
    have hGS : ContDiffAt ℝ 2 G (μ t) := (hReg k (μ t) (hμ ht) hj).1
    have hGne : deriv G (μ t) ≠ 0 := (hReg k (μ t) (hμ ht) hj).2
    have hμS : ContDiff ℝ 2 μ := ((contDiff_lineMap a b).comp (contDiff_lineMap u v)).sub contDiff_const
    have hμD : HasDerivAt μ ((v-u) * (b-a)) t :=
      ((hasDerivAt_lineMap (a := a) (b := b) (x := lineMap u v t)).scomp t
        (hasDerivAt_lineMap (a := u) (b := v) (x := t))).sub_const _
    change ContDiffAt ℝ 2 (G ∘ μ) t ∧ deriv (G ∘ μ) t ≠ 0
    refine ⟨hGS.comp t hμS.contDiffAt,?_⟩
    rw [((hGS.differentiableAt (by decide)).hasDerivAt.scomp t hμD).deriv]
    exact smul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv.ne') (sub_ne_zero.mpr hab.ne')) hGne

end LeanGeometry.Ilmanen1995
