module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleAnalyticTransition
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitAnalytic
import LeanGeometry.Geometry.Complex.BoundedAnalyticExtension
import LeanGeometry.Geometry.Complex.InvariantAnalyticExtension
import LeanGeometry.Geometry.Complex.OrbitAnalyticDescent

/-! # Bounded holomorphic extension on a regular circle quotient -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology
open KAWA MulAction
open scoped Manifold ContDiff Classical

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- The scalar analytic structure of a quotient chart satisfies bounded
extension across the zero set of every nonzero holomorphic germ. The
extension is unique as a germ on the quotient. -/
theorem exists_analyticAt_comp_proj_of_bounded_off_zero {z : E} (hz : z ∈ C.U)
    {h f : Q → ℂ} {M : ℝ} (hh : AnalyticAt ℂ (h ∘ C.proj) z)
    (hn : ¬ (∀ᶠ q in 𝓝 (C.proj z), h q = 0))
    (hf : ∀ᶠ y in 𝓝 z, h (C.proj y) ≠ 0 →
      AnalyticAt ℂ (f ∘ C.proj) y ∧ ‖f (C.proj y)‖ ≤ M) :
    ∃ a : Q → ℂ, AnalyticAt ℂ (a ∘ C.proj) z ∧
      (∀ᶠ q in 𝓝 (C.proj z), h q ≠ 0 → a q = f q) ∧
      ∀ b : Q → ℂ, AnalyticAt ℂ (b ∘ C.proj) z →
        (∀ᶠ q in 𝓝 (C.proj z), h q ≠ 0 → b q = f q) → b =ᶠ[𝓝 (C.proj z)] a := by
  let := C.finite
  let := Fintype.ofFinite H
  rw [← C.map_nhds_proj hz, eventually_map] at hn
  obtain ⟨F, hF, he, hu⟩ := exists_analyticAt_of_bounded_off_zero
    (f := f ∘ C.proj) (M := M) hh hn hf
  obtain ⟨G, hG, hg, hi⟩ := exists_analyticAt_invariant_of_eventually_eq_off_zero C.ρ
    (C.eventually_comp_proj_eq_of_fix h hz) (C.eventually_comp_proj_eq_of_fix f hz) hF he
  obtain ⟨L, hL, hl⟩ := exists_analyticAt_comp_orbitMoments C.ρ hG hi
  obtain ⟨P, hP, -, -⟩ := C.exists_orbitMoments_comp_proj
  let a := L ∘ P
  have hEq : (a ∘ C.proj) =ᶠ[𝓝 z] G := by
    filter_upwards [C.isOpen_U.eventually_mem hz, hl] with y hy hy'
    change L (P (C.proj y)) = G y
    rw [hP y hy]
    exact hy'
  refine ⟨a, hG.congr hEq.symm, ?_, ?_⟩
  · rw [← C.map_nhds_proj hz, eventually_map]
    filter_upwards [hEq, hg] with y hy hy' hn'
    exact hy.trans (hy' hn')
  · intro b hb hbe
    rw [← C.map_nhds_proj hz, eventually_map] at hbe
    rw [← C.map_nhds_proj hz]
    exact eventually_map.mpr ((hu (b ∘ C.proj) hb hbe).trans ((hu G hG hg).symm.trans hEq.symm))

/-- Holomorphicity in the complement can be checked at any lift. The
extended function has an analytic germ in every chart over the point. -/
theorem exists_analyticAt_all_charts_of_bounded_off_zero
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) ω
      (fun y : X ↦ g • y)) {z : E} (hz : z ∈ C.U)
    {h f : Q → ℂ} {M : ℝ} (ha : AnalyticAt ℂ (h ∘ C.proj) z)
    (hn : ¬ (∀ᶠ q in 𝓝 (C.proj z), h q = 0))
    (hf : ∀ᶠ q in 𝓝 (C.proj z), h q ≠ 0 → ‖f q‖ ≤ M ∧
      ∃ (x' : hw.circleLevel u hgen t) (D : hw.CircleQuotientChart u hgen t x')
        (v : E), v ∈ D.U ∧ D.proj v = q ∧ AnalyticAt ℂ (f ∘ D.proj) v) :
    ∃ a : Q → ℂ, (∀ᶠ q in 𝓝 (C.proj z), h q ≠ 0 → a q = f q) ∧
      ∀ (x' : hw.circleLevel u hgen t) (D : hw.CircleQuotientChart u hgen t x')
        (v : E), v ∈ D.U → D.proj v = C.proj z → AnalyticAt ℂ (a ∘ D.proj) v := by
  rw [← C.map_nhds_proj hz, eventually_map] at hf
  have he : ∀ᶠ y in 𝓝 z, h (C.proj y) ≠ 0 →
      AnalyticAt ℂ (f ∘ C.proj) y ∧ ‖f (C.proj y)‖ ≤ M := by
    filter_upwards [C.isOpen_U.eventually_mem hz, hf] with y hy hfy hny
    obtain ⟨hb, x', D, v, hv, hq, hd⟩ := hfy hny
    exact ⟨(C.analyticAt_comp_proj_iff_of_proj_eq D hh f hy hv hq.symm).mpr hd, hb⟩
  obtain ⟨a, h, hEq, -⟩ := C.exists_analyticAt_comp_proj_of_bounded_off_zero hz ha hn he
  exact ⟨a, hEq, fun _ D _ hv hq ↦
    (C.analyticAt_comp_proj_iff_of_proj_eq D hh a hz hv hq.symm).mp h⟩

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
