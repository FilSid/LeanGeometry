module

public import LeanGeometry.GMT.QValued.DLSComplexTangential
public import LeanGeometry.GMT.QValued.DLSStationarity
import LeanGeometry.GMT.QValued.DLSIntervalTrace
import LeanGeometry.GMT.QValued.DLSVariationIntegrable
import LeanGeometry.GMT.QValued.DLSEmbeddedTrace

/-! # Planar Sobolev slicing and the exact boundary energy

On almost every circle the trace admits a closed Sobolev representative.
Its energy is the surface integral of the total energy density minus
the surface integral of the squared normal derivatives.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal NNReal
attribute [local instance] matchingMetric

local notation "X" => (Source 2)
local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "μ" => (volume.restrict 𝓘)

variable {c : X} {R r : ℝ} {n Q : ℕ} {f : X → Sym (Source n) Q}
  {a : X → Fin Q → Source n} {L : X → Fin Q → X →L[ℝ] Source n}

private theorem realize_loop {D : ℝ} (hr : 0 < r)
    (ht : HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f f)
    {g : ℝ → Sym (Source n) Q} (he : g =ᵐ[μ] (f ∘ dlsCirclePoint c r))
    (hg : HasCircleEnergy g (r*D)) :
    ∃ b : X → Sym (Source n) Q, HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f b ∧
      HasPlanarBoundaryEnergy c r b D := by
  let b (x : X) := g (dlsAngle (dlsPlane.symm (dlsZoom c hr x)))
  have hb (t : ℝ) (ht : t ∈ 𝓘) : b (dlsCirclePoint c r t) = g t := by
    have H (x : ℝ) (hx : x ∈ Ioc 0 𝓛) : b (dlsCirclePoint c r x) = g x := by
      have he' := dlsAngle_phase zero_lt_one hx
      rw [Complex.ofReal_one,one_mul] at he'
      unfold b
      rw [dlsCirclePoint,← dlsZoom_symm c hr,Homeomorph.apply_symm_apply,dlsUnitCircle,
        dlsPlane.symm_apply_apply]
      exact congrArg g he'
    rcases ht.1.eq_or_lt with h|h
    · subst t
      have hh : dlsCirclePoint c r 𝓛 = dlsCirclePoint c r 0 := by
        change c + r • dlsPlane (dlsPhase 𝓛) = c + r • dlsPlane (dlsPhase 0)
        rw [dlsPhase_period,dlsPhase_zero]
      rw [← hh,H _ ⟨by positivity,le_rfl⟩,hg.1.2.2.1]
    exact H t ⟨h,ht.2⟩
  refine ⟨b,ht.congr_boundary (dls_ae_boundary_of_angles c hr ?_),
    (hasPlanarBoundaryEnergy_iff hr).mpr ?_⟩
  · filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t h h'
    exact h.symm.trans (hb t h').symm
  · obtain ⟨hs,B,hB,hD⟩ := hg
    have hp : 0 ≤ 𝓛 := by positivity
    have heq : (b ∘ dlsCirclePoint c r) =ᵐ[μ] g :=
      (ae_restrict_mem measurableSet_Icc).mono hb
    have hl := hB.congr hp heq.symm
    refine ⟨⟨hs.1,hs.2.1.congr (fun t ht => hb t ht),?_,B,hl.1⟩,B,hl,hD⟩
    exact (hb _ (right_mem_Icc.mpr hp)).trans (hs.2.2.1.trans (hb _ (left_mem_Icc.mpr hp)).symm)

variable [NeZero n] [NeZero Q]

/-- The trace exists on almost every circle as an angular Sobolev loop.
The identity uses any a.e. labeling of the approximate differential. -/
theorem dls_ae_planar_boundary_energy (hf : MemMetricSobolev (ball c R) 2 f)
    (hd : ∀ᵐ x ∂volume.restrict (ball c R), HasApproxQFDerivAt f (a x) (L x) x) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ b : X → Sym (Source n) Q,
      HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f b ∧
      HasPlanarBoundaryEnergy c r b (dlsTangentialEnergy c r L) := by
  let U : Opens X := ⟨ball c R,isOpen_ball⟩
  obtain ⟨N,C,ξ,hC,hi,hξ,hinv,hloc,hE⟩ := dls_white_energy_embedding Q n
  obtain ⟨G,hG,_⟩ := hE 2 U isBounded_ball _ hf
  have hs := dls_plane_jet_speed isBounded_ball hf hξ hloc hG
  have hfull : IntegrableOn (fun y => dlsSheetEnergy (L y)) (ball c R) :=
    (dls_dirichlet_of_approx (Ω:=U) isBounded_ball hf hd).1
  have hnormal := integrableOn_dlsNormalEnergy (Ω:=U) isBounded_ball hf hd c
  have htan : IntegrableOn (fun y => dlsSheetEnergy (L y) - dlsNormalEnergy c y (L y)) (ball c R) :=
    hfull.sub hnormal
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ae_planar_trace hf,
    hG.circle_restriction,dls_ae_angles hd,dls_ae_angles hs,
    dls_integrable_angles htan] with r hr ht hh hd' hs' hT
  obtain ⟨h,ha,hp,hder,he⟩ := hh
  obtain ⟨g,hgf,hg⟩ := dls_circle_lift_white (f:=f ∘ dlsCirclePoint c r)
    hC hi hξ hinv hloc ha hp hder (he.mono fun _ h => h.1.symm)
  apply realize_loop hr.1 ht hgf
  have he' : (∫ t in 𝓘, ‖deriv h t‖^2) = r * dlsTangentialEnergy c r L := by
    rw [dlsTangentialEnergy,hT.2,← mul_assoc,← sq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he,hd',hs'] with t ht hdt hst
    rw [ht.2.deriv,hst _ _ hdt]
    exact dls_tangential_energy _ c hr.1 t
  rwa [← he']

end LeanGeometry.QValued
