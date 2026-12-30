module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChartData
public import LeanGeometry.Geometry.Kahler.CircleReductionPotential
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! # Holomorphic flow coordinates for the circle quotient

The first coordinate is complex flow time, and the remaining coordinates
parametrize the transverse disk. Composing the flow box with a chart of the
original atlas gives a holomorphic map in ordinary vector coordinates with
invertible derivative throughout the open box. The imaginary-time graph
represents the chosen slice and also meets each nearby Hamiltonian level.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter Set IsManifold
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)
local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "M" => 𝓘(ℂ, W)
local notation "J" => 𝓘(ℂ, ℂ × V)
local notation "L" => (Fin.consEquivL ℂ (fun _ : Fin (m + 1) ↦ ℂ))

/-- The domain on which the flow box and the original chart both apply. -/
@[expose] def coordDomain : Set W :=
  {p | (p 0, fun i : Fin m ↦ p i.succ) ∈ C.box.source}

theorem isOpen_coordDomain : IsOpen C.coordDomain :=
  C.box.open_source.preimage (L).symm.continuous

/-- The holomorphic flow coordinates expressed in the original chart. -/
@[expose] noncomputable def coordMap (p : W) : W :=
  C.q.val (C.F (p 0, fun i : Fin m ↦ p i.succ))

variable {p : Fin (m + 1) → ℂ}

theorem coordMap_mem_target (hp : p ∈ C.coordDomain) : C.coordMap p ∈ C.q.val.target :=
  C.q.val.map_source (C.generator_on _ hp).1

theorem symm_coordMap (hp : p ∈ C.coordDomain) :
    C.q.val.symm (C.coordMap p) = C.F (p 0, fun i : Fin m ↦ p i.succ) :=
  C.q.val.left_inv (C.generator_on _ hp).1

private theorem coordMap_regular (hp : p ∈ C.coordDomain) :
    ContDiffAt ℂ ω C.coordMap p ∧ (fderiv ℂ C.coordMap p).IsInvertible := by
  let B : OpenPartialHomeomorph (ℂ × V) X := C.box
  let G := C.q.val ∘ B ∘ (L).symm
  have hl : IsLocalDiffeomorphAt M J ω (L).symm p := by
    let a := (L).symm.toHomeomorph.toOpenPartialHomeomorph
    exact PartialDiffeomorph.isLocalDiffeomorphAt M J ω
      ⟨a.toPartialEquiv, a.open_source, a.open_target,
        (L).symm.contDiff.contMDiff.contMDiffOn, (L).contDiff.contMDiff.contMDiffOn⟩
      (mem_univ _)
  have hb : IsLocalDiffeomorphAt J M ω B ((L).symm p) :=
    PartialDiffeomorph.isLocalDiffeomorphAt J M ω
      ⟨B.toPartialEquiv, B.open_source, B.open_target, C.holomorphic, C.holomorphic_symm⟩ hp
  have hq : IsLocalDiffeomorphAt M M ω C.q.val (B ((L).symm p)) := by
    have h := subset_maximalAtlas (I := M) (n := ω) C.q.property
    have ht := (C.generator_on _ hp).1
    rw [C.F_eq hp] at ht
    exact PartialDiffeomorph.isLocalDiffeomorphAt M M ω
      ⟨C.q.val.toPartialEquiv, C.q.val.open_source, C.q.val.open_target,
        contMDiffOn_of_mem_maximalAtlas h, contMDiffOn_symm_of_mem_maximalAtlas h⟩ ht
  have hg : IsLocalDiffeomorphAt M M ω G p := hl.comp M W (hb.comp M W hq)
  have he : C.coordMap =ᶠ[𝓝 p] G := (C.isOpen_coordDomain.eventually_mem hp).mono
    fun _ h ↦ congrArg C.q.val (C.F_eq h)
  have hd := hg.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hd
  rw [he.fderiv_eq]
  exact ⟨(contMDiffAt_iff_contDiffAt.mp hg.contMDiffAt).congr_of_eventuallyEq he, hd⟩

theorem coordMap_holomorphic (hp : p ∈ C.coordDomain) :
    ContDiffAt ℂ ω C.coordMap p :=
  (C.coordMap_regular hp).1

theorem isInvertible_fderiv_coordMap (hp : p ∈ C.coordDomain) :
    (fderiv ℂ C.coordMap p).IsInvertible :=
  (C.coordMap_regular hp).2

/-- The first coordinate differentiates to the actual Hamiltonian generator. -/
theorem fderiv_coordMap_single (hp : p ∈ C.coordDomain) :
    fderiv ℂ C.coordMap p (Pi.single 0 1) = Complex.I • hw.chartGradient u C.q (C.coordMap p) := by
  let v : V := fun i ↦ p i.succ
  have hline : HasDerivAt (fun s : ℂ ↦ L (s,v)) (Pi.single 0 1) (p 0) := by
    have hh : HasDerivAt (fun s : ℂ ↦ (s,v)) (1,0) (p 0) :=
      (hasDerivAt_id' (p 0)).prodMk (hasDerivAt_const (p 0) v)
    have hd := (L).hasFDerivAt.comp_hasDerivAt (p 0) hh
    have he : L (1,0) = Pi.single 0 1 := by
      funext i
      change (Fin.cons (1 : ℂ) (0 : V) : W) i = _
      cases i using Fin.cases <;> simp
    rw [← he]
    exact hd
  have h0 : L (p 0,v) = p := (L).apply_symm_apply p
  have hd : HasFDerivAt C.coordMap (fderiv ℂ C.coordMap p) (L (p 0,v)) := by
    rw [h0]
    exact ((C.coordMap_holomorphic hp).differentiableAt (by simp)).hasFDerivAt
  apply (hd.comp_hasDerivAt (p 0) hline).unique
  have h := (C.generator_on (p 0,v) hp).2
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun s ↦ congrArg (C.q.val ∘ C.F) ((L).symm_apply_apply (s,v))

private theorem section_pair (b : V → ℝ) (z : V) :
    (circleReductionSection b z 0, fun i : Fin m ↦ circleReductionSection b z i.succ) =
      (b z • Complex.I, z) := by
  simp only [circleReductionSection_zero, circleReductionSection_succ, Complex.real_smul,
    mul_comm Complex.I]

variable {z : Fin m → ℂ}

private theorem section_mem {b : V → ℝ} (h : (b z • Complex.I, z) ∈ C.box.source) :
    circleReductionSection b z ∈ C.coordDomain := by
  change (circleReductionSection b z 0, fun i : Fin m ↦ circleReductionSection b z i.succ) ∈
    C.box.source
  erw [section_pair]
  exact h

theorem sectionHeight_smooth (hz : z ∈ C.U) :
    ContDiffAt ℝ ∞ (fun b : V ↦ C.y (t,b)) z :=
  (C.smooth_height z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem section_mem_source (hz : z ∈ C.U) :
    circleReductionSection (fun b : V ↦ C.y (t,b)) z ∈ C.coordDomain :=
  C.section_mem (C.graph_mem z hz)

theorem symm_coordMap_section (hz : z ∈ C.U) :
    C.q.val.symm (C.coordMap (circleReductionSection (fun b : V ↦ C.y (t,b)) z)) =
      (C.σ z).val := by
  erw [C.symm_coordMap (C.section_mem_source hz), section_pair, C.σ_eq z hz]

theorem level_coordMap_section (hz : z ∈ C.U) :
    u (C.q.val.symm (C.coordMap (circleReductionSection (fun b : V ↦ C.y (t,b)) z))) = t := by
  erw [C.symm_coordMap_section hz]
  exact (C.σ z).property

/-- The same flow coordinates realize a smooth height on nearby levels. -/
theorem eventually_coordMap_section :
    ∀ᶠ r in 𝓝 (t, (0 : V)), let p := circleReductionSection (fun b : V ↦ C.y (r.1,b)) r.2
      p ∈ C.coordDomain ∧ u (C.q.val.symm (C.coordMap p)) = r.1 := by
  have hc := C.height.self_of_nhds.1.continuousAt
  have hg : Tendsto (fun r : ℝ × V ↦ (C.y r • Complex.I, r.2)) (𝓝 (t,0)) (𝓝 0) := by
    simpa only [C.y_zero, zero_smul, Prod.mk_zero_zero] using!
      (hc.tendsto.smul (tendsto_const_nhds (x := Complex.I))).prodMk_nhds
        (continuous_snd.tendsto (t, (0 : V)))
  filter_upwards [C.height, hg.eventually (C.box.open_source.eventually_mem C.zero_mem_source)]
    with r hr hg'
  have hp : circleReductionSection (fun b : V ↦ C.y (r.1,b)) r.2 ∈ C.coordDomain :=
    C.section_mem hg'
  refine ⟨hp, ?_⟩
  erw [C.symm_coordMap hp, section_pair]
  exact hr.2.1

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
