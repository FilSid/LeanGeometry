module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleOrbitMoments

/-! # Scalar germs in orbit coordinates on a circle quotient chart -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set Topology KAWA MulAction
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
local notation "Y" => ((H ⊕ H → Option (Fin n)) → ℂ)

/-- The lifted germ is invariant under the stabilizer of its base point. -/
theorem eventually_comp_proj_eq_of_fix (f : Q → ℂ) {z : E} (hz : z ∈ C.U) :
    ∀ g : H, C.ρ g z = z →
      ∀ᶠ y in 𝓝 z, (f ∘ C.proj) (C.ρ g y) = (f ∘ C.proj) y := by
  intro g _
  filter_upwards [C.isOpen_U.eventually_mem hz] with y hy
  exact congrArg f (Quotient.sound (orbitRel_apply.mpr ⟨g.val, (C.σ_equivariant y hy g).symm⟩))

/-- Projection sends the neighborhoods of any lift onto those of its orbit. -/
theorem map_nhds_proj {z : E} (hz : z ∈ C.U) :
    Filter.map C.proj (𝓝 z) = 𝓝 (C.proj z) := by
  let a : C.U := ⟨z, hz⟩
  have hv : Filter.map Subtype.val (𝓝 a) = 𝓝 z :=
    C.isOpen_U.isOpenMap_subtype_val.map_nhds_eq (x := a) continuous_subtype_val.continuousAt
  rw [← hv, Filter.map_map]
  exact C.isOpenMap_proj.map_nhds_eq (x := a) C.continuousOn_proj.domRestrict.continuousAt

section

variable [Fintype (stabilizer Circle x.val)]

/-- An ambient function represents the scalar germ on the quotient if and
only if it agrees with the lifted germ in orbit coordinates. -/
theorem eventually_orbitMoments_eq_iff (f : Q → ℂ) {z : E} (hz : z ∈ C.U)
    (P : Q → Y) (hP : ∀ y ∈ C.U, P (C.proj y) = orbitMoments C.ρ y) (F : Y → ℂ) :
    (∀ᶠ y in 𝓝 z, F (orbitMoments C.ρ y) = f (C.proj y)) ↔
      ∀ᶠ q in 𝓝 (C.proj z), F (P q) = f q := by
  rw [← C.map_nhds_proj hz, eventually_map]
  refine eventually_congr ?_
  filter_upwards [C.isOpen_U.eventually_mem hz] with y hy
  rw [hP y hy]

/-- An analytic ambient representative gives an analytic lift, including
at points with nontrivial stabilizer. -/
theorem analyticAt_comp_proj_of_orbitMoments (f : Q → ℂ) {z : E} (hz : z ∈ C.U)
    (P : Q → Y) (hP : ∀ y ∈ C.U, P (C.proj y) = orbitMoments C.ρ y)
    (F : Y → ℂ) (hF : AnalyticAt ℂ F (P (C.proj z)))
    (he : ∀ᶠ q in 𝓝 (C.proj z), F (P q) = f q) :
    AnalyticAt ℂ (f ∘ C.proj) z := by
  rw [hP z hz] at hF
  exact (hF.comp (contDiff_orbitMoments C.ρ).contDiffAt.analyticAt).congr
    ((C.eventually_orbitMoments_eq_iff f hz P hP F).mpr he)

end

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
