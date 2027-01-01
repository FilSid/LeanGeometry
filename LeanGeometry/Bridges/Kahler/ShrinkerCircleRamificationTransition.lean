module

public import LeanGeometry.Bridges.Kahler.RamificationProductTransition
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchTransition
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleReducedDeterminant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ramification and the reduced volume on a common overlap

The squared modulus of the ramification product divided by the reduced
determinant transforms by the squared modulus of a holomorphic unit.
The multiplicative identity holds also at intersections of the reflecting
hyperplanes. We take logarithms only off their union.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter
open scoped Manifold ContDiff Topology ComplexOrder

private theorem ramification_change {c d : ℝ} {p q h j : ℂ}
    (hc : 0 < c) (hd : 0 < d) (hh : h ≠ 0)
    (hv : c = Complex.normSq j * d) (hp : q = h * p) :
    Complex.normSq q / d = Complex.normSq (h * j) * (Complex.normSq p / c) ∧
      (p ≠ 0 → -Real.log d + Real.log (Complex.normSq q) =
        -Real.log c + Real.log (Complex.normSq p) + Real.log (Complex.normSq (h * j))) := by
  have hj : Complex.normSq j ≠ 0 := fun e ↦ hc.ne' (by rw [hv, e, zero_mul])
  have hn := Complex.normSq_eq_zero.not.mpr hh
  rw [hp, map_mul, map_mul, hv]
  constructor
  · field_simp
  · intro he
    rw [Real.log_mul hj hd.ne', Real.log_mul hn (Complex.normSq_eq_zero.not.mpr he),
      Real.log_mul hn hj]
    ring

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 2) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 2) → ℂ) ω X] {w : ↥(closedForms (m + 2) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (m + 2) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 2) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x) (D : hw.CircleQuotientChart u hgen t x')

local notation "E" => (Fin (m + 1) → ℂ)
local notation "K" => 𝓘(ℂ, E)

variable [T2Space X]

/-- A single change of transverse coordinates compares the complete ramification
products and reduced volume densities. Both equalities hold on a neighborhood
of the chosen lift, with no restriction on its isotropy. -/
theorem exists_ramification_transition
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 2) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
      (fun y : X ↦ g • y))
    (hp : ∀ (g : Circle) (q : Chart (m + 2) X) b, b ∈ q.val.target →
      ∀ v p, pullbackPairing w (fun y : X ↦ g • y) q b v p = w.val q b ![v, p])
    {z v : E} (hz : z ∈ C.U) (hv : v ∈ D.U) (he : C.proj z = D.proj v) :
    letI := C.finite
    letI := D.finite
    let B := ramificationCoordinates C.ρ C.injective
    let B' := ramificationCoordinates D.ρ D.injective
    ∃ (A : E → E) (h : E → ℂ), A z = v ∧ IsLocalDiffeomorphAt K K ω A z ∧
      ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧ C.proj a = D.proj (A a) ∧
        AnalyticAt ℂ h a ∧ h a ≠ 0 ∧
        (C.reducedMatrix a).det =
          (Complex.normSq (fderiv ℂ A a).toLinearMap.det : ℂ) * (D.reducedMatrix (A a)).det ∧
        ramificationProduct D.ρ B' (A a) = h a * ramificationProduct C.ρ B a ∧
        let p := ramificationProduct C.ρ B a
        let q := ramificationProduct D.ρ B' (A a)
        let k := h a * (fderiv ℂ A a).toLinearMap.det
        Complex.normSq q / (D.reducedMatrix (A a)).det.re =
          Complex.normSq k * (Complex.normSq p / (C.reducedMatrix a).det.re) ∧
        (p ≠ 0 → -Real.log (D.reducedMatrix (A a)).det.re + Real.log (Complex.normSq q) =
          -Real.log (C.reducedMatrix a).det.re + Real.log (Complex.normSq p) +
            Real.log (Complex.normSq k)) := by
  let := C.finite
  let := D.finite
  intro B B'
  obtain ⟨g, A, T, φ, hg, ha, -, hA, ht, hφ, htr, hl⟩ := C.exists_equivariant_transition D hh hz hv he
  have hdet := C.eventually_det_reducedMatrix_transition D hh hp hz hv hg (A := A) (B := T)
    (contMDiffAt_iff_contDiffAt.mp hA.contMDiffAt) ht (htr.mono fun _ h ↦ h.2.2.2)
  obtain ⟨e, hp, hm⟩ := C.exists_branch_equiv_of_transition D hA φ hφ
    (hl.mono fun _ h k ↦ (h.2.2.2.2.2.2 k).1)
  obtain ⟨h, hh₁, hh₂, hh₃⟩ := exists_analyticAt_unit_mul_ramificationProduct C.ρ D.ρ B B'
    hA ha e (fun P ↦ (hp P).2.2.2) hm
  refine ⟨A, h, ha, hA, ?_⟩
  filter_upwards [hl, hh₁.eventually_analyticAt, hh₁.continuousAt.eventually_ne hh₂, hh₃, hdet]
    with a hmem hhol hn heq hd
  have hc := (Complex.pos_iff.mp (C.reducedMatrix_spec hmem.1).1.det_pos).1
  have hd' := (Complex.pos_iff.mp (D.reducedMatrix_spec hmem.2.1).1.det_pos).1
  refine ⟨hmem.1, hmem.2.1, hmem.2.2.2.2.1, hhol, hn, hd, heq,
    ramification_change hc hd' hn ?_ heq⟩
  rw [hd, Complex.re_ofReal_mul]

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
