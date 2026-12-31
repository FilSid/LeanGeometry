module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchVolume
import LeanGeometry.Bridges.Kahler.ShrinkerCircleTransitionLevel
import LeanGeometry.Geometry.Complex.NormalPowerDescent

/-! # Holomorphic changes of ordinary branch coordinates

Write each power chart in the original transverse space. Its change of
coordinates with another such chart has a local holomorphic lift near
every representative of an orbit in the overlap. Descent through the
first power proves holomorphicity across the branch. Reversing the two
charts gives the holomorphic inverse.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart

open KAWA Filter Set MulAction
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    {C : hw.CircleQuotientChart u hgen t x} {D : hw.CircleQuotientChart u hgen t x'}
    {L M : Submodule ℂ (Fin m → ℂ)} (P : C.BranchPowerChart L) (R : D.BranchPowerChart M)

local notation "V" => (Fin m → ℂ)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))
local notation "K" => 𝓘(ℂ, V)

/-- The coordinate homeomorphism as a chart on the ordinary level quotient. -/
@[expose] noncomputable def chart : OpenPartialHomeomorph Q V := by
  let : Nonempty Q := ⟨C.proj 0⟩
  let f : Q → V := Function.extend Subtype.val (Subtype.val ∘ P.coordinates) 0
  have he (y : ↥(C.proj '' P.U)) : f y.val = (P.coordinates y).val :=
    Subtype.val_injective.extend_apply _ _ y
  have h : (C.proj '' P.U).domRestrict f = Subtype.val ∘ P.coordinates := funext he
  have hb : BijOn f (C.proj '' P.U) (P.B.normalPower '' P.U) := by
    refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
    · rw [he ⟨y, hy⟩]
      exact (P.coordinates ⟨y, hy⟩).property
    · intro y hy z hz heq
      rw [he ⟨y, hy⟩, he ⟨z, hz⟩] at heq
      exact congrArg Subtype.val (P.coordinates.injective (Subtype.ext heq))
    · intro z hz
      obtain ⟨y, hy⟩ := P.coordinates.surjective ⟨z, hz⟩
      exact ⟨y.val, y.property, (he y).trans (congrArg Subtype.val hy)⟩
  have hc : ContinuousOn f (C.proj '' P.U) := by
    rw [continuousOn_iff_continuous_domRestrict, h]
    exact continuous_subtype_val.comp P.coordinates.continuous
  have ho : IsOpenMap ((C.proj '' P.U).domRestrict f) := by
    rw [h]
    exact P.isOpen_image_normalPower.isOpenMap_subtype_val.comp P.coordinates.isOpenMap
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict (hb.toPartialEquiv _ _ _) hc ho
    P.isOpen_image

@[simp] theorem chart_source : P.chart.source = C.proj '' P.U := rfl

@[simp] theorem chart_target : P.chart.target = P.B.normalPower '' P.U := rfl

theorem chart_apply {q : Q} (hq : q ∈ C.proj '' P.U) :
    P.chart q = (P.coordinates ⟨q, hq⟩).val :=
  Subtype.val_injective.extend_apply (Subtype.val ∘ P.coordinates) 0 ⟨q, hq⟩

theorem chart_proj {z : V} (hz : z ∈ P.U) :
    P.chart (C.proj z) = P.B.normalPower z :=
  (P.chart_apply (mem_image_of_mem _ hz)).trans (P.coordinates_proj ⟨z, hz⟩)

theorem chart_symm_normalPower {z : V} (hz : z ∈ P.U) :
    P.chart.symm (P.B.normalPower z) = C.proj z := by
  rw [← P.chart_proj hz]
  exact P.chart.left_inv (show C.proj z ∈ C.proj '' P.U from mem_image_of_mem _ hz)

/-- The overlap expressed in the coordinates of the first chart. -/
theorem chart_change_source :
    (P.chart.symm.trans R.chart).source =
      P.B.normalPower '' (P.U ∩ C.proj ⁻¹' (D.proj '' R.U)) := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, chart_target,
    chart_source]
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hv⟩
    rw [mem_preimage, P.chart_symm_normalPower hz] at hv
    exact ⟨z, ⟨hz, hv⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hv⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hz, ?_⟩
    rwa [mem_preimage, P.chart_symm_normalPower hz]

theorem chart_change_normalPower {z v : V} (hz : z ∈ P.U) (hv : v ∈ R.U)
    (he : C.proj z = D.proj v) :
    (P.chart.symm.trans R.chart) (P.B.normalPower z) = R.B.normalPower v := by
  rw [OpenPartialHomeomorph.trans_apply, P.chart_symm_normalPower hz, he, R.chart_proj hv]

variable (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
    (fun b : X ↦ g • b))

include hh

/-- The actual coordinate change is holomorphic on the entire overlap. -/
theorem analyticOnNhd_chart_change :
    AnalyticOnNhd ℂ (P.chart.symm.trans R.chart) (P.chart.symm.trans R.chart).source := by
  let := C.finite
  rw [P.chart_change_source R]
  refine P.B.analyticOnNhd_of_comp_normalPower
    ((C.continuousOn_proj.mono P.subset).isOpen_inter_preimage P.isOpen_U R.isOpen_image) ?_
  rintro z ⟨hz, v, hv, he⟩
  obtain ⟨_, A, _, _, _, hav, _, ha, _, _, _, ht⟩ :=
    C.exists_equivariant_transition D hh (P.subset hz) (R.subset hv) he.symm
  have ha' := contMDiffAt_iff_contDiffAt.mp ha.contMDiffAt
  have hm : ∀ᶠ a in 𝓝 z, A a ∈ R.U :=
    ha'.continuousAt.eventually (R.isOpen_U.eventually_mem (hav.symm ▸ hv))
  apply DifferentiableAt.differentiableWithinAt
  apply ((R.B.contDiff_normalPower.contDiffAt.comp z ha').differentiableAt
    (by simp)).congr_of_eventuallyEq
  filter_upwards [P.isOpen_U.eventually_mem hz, hm, ht] with a hpa hra htr
  exact P.chart_change_normalPower R hpa hra htr.2.2.2.2.1

/-- These charts are compatible in the complex analytic structure groupoid. -/
theorem chart_change_mem_contDiffGroupoid :
    P.chart.symm.trans R.chart ∈ contDiffGroupoid ω K := by
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid, mfld_simps]
  exact ⟨(P.analyticOnNhd_chart_change R hh).contDiffOn_of_completeSpace,
    (R.analyticOnNhd_chart_change P hh).contDiffOn_of_completeSpace⟩

/-- At every point of its source, the coordinate change is a local biholomorphism. -/
theorem isLocalDiffeomorphOn_chart_change :
    IsLocalDiffeomorphOn K K ω (P.chart.symm.trans R.chart) (P.chart.symm.trans R.chart).source := by
  let e := P.chart.symm.trans R.chart
  intro z
  exact PartialDiffeomorph.isLocalDiffeomorphAt K K ω
    ⟨e.toPartialEquiv, e.open_source, e.open_target,
      contMDiffOn_iff_contDiffOn.mpr
        (P.analyticOnNhd_chart_change R hh).contDiffOn_of_completeSpace,
      contMDiffOn_iff_contDiffOn.mpr
        (R.analyticOnNhd_chart_change P hh).contDiffOn_of_completeSpace⟩ z.property

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart.BranchPowerChart
