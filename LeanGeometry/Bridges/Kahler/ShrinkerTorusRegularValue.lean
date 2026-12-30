module

public import LeanGeometry.Analysis.MomentCriticalValues
public import LeanGeometry.Bridges.Kahler.ShrinkerMomentQuadratic

/-! # Regular values of proper torus Hamiltonians

The moment component of a direction is critical exactly where that
direction has zero velocity. At such a point the closed subgroup generated
by all zero-velocity directions fixes the point. The equivariant Darboux
chart for this subgroup makes the centered component quadratic, so its
critical values are locally finite when the component is proper. This
gives the small positive regular values used in Sun–Zhang, Proposition 3.10.
-/

public section

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA TauCeti Set Filter Topology
open scoped Manifold ContDiff

attribute [local instance] KAWA.real_smooth_manifold

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {G : Type*} [TopologicalSpace G] [Group G] [MulAction G X]
local notation "V" => (Fin n → ℂ)
local notation "J" => 𝓘(ℝ, V)

variable (hw : IsPositiveForm w) (e : G ≃ₜ* (Fin k → Circle))
    (hh : ∀ g : G, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun x : X ↦ g • x))
    (hp : ∀ (g : G) (q : Chart n X) z, z ∈ q.val.target →
      ∀ u v, pullbackPairing w (fun x : X ↦ g • x) q z u v = w.val q z ![u, v])
    (μ : X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hm : ∀ ξ : Fin k → ℝ, ∃ u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯, (∀ x, μ x ξ = u x) ∧
      ∀ (q : Chart n X) z, z ∈ q.val.target →
        torusGenerator e q z ξ = Complex.I • hw.chartGradient u q z)
    (ξ : Fin k → ℝ)

include hm

/-- A moment component is critical at a point exactly when the
corresponding infinitesimal torus action vanishes there. -/
theorem mem_criticalPoints_torusComponent_iff (p : X) :
    p ∈ criticalPoints J (fun x ↦ μ x ξ) ↔
      torusGenerator e (achart V p) (chartAt V p p) ξ = 0 := by
  obtain ⟨u, hu, hgen⟩ := hm ξ
  let q := achart V p
  have hz : q.val p ∈ q.val.target := q.val.map_source (mem_chart_source _ _)
  rw [show (fun x ↦ μ x ξ) = u from funext hu,
    mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero]
  change fderiv ℝ (u ∘ q.val.symm) (q.val p) = 0 ↔ torusGenerator e q (q.val p) ξ = 0
  rw [hgen q _ hz, smul_eq_zero, or_iff_right Complex.I_ne_zero]
  constructor
  · intro hd
    by_contra hn
    have h := hw q _ hz _ hn
    rw [hw.chartGradient_pairing u q hz, hd, zero_apply] at h
    exact lt_irrefl _ h
  · intro hv
    ext v
    rw [← hw.chartGradient_pairing u q hz, hv]
    exact (w.val q _).map_coord_zero (0 : Fin 2) rfl

private theorem contMDiff_component : ContMDiff J 𝓘(ℝ) 1 (fun x ↦ μ x ξ) := by
  obtain ⟨u, hu, -⟩ := hm ξ
  rw [show (fun x ↦ μ x ξ) = u from funext hu]
  exact u.contMDiff.of_le (by simp)

variable [T2Space X] [IsTopologicalGroup G] [ContinuousSMul G X]

include hh hp

/-- No properness is needed for local constancy on the critical set. -/
theorem eventuallyEq_on_criticalPoints_torusComponent (p : X)
    (hcrit : p ∈ criticalPoints J (fun x ↦ μ x ξ)) :
    ∀ᶠ q in 𝓝[criticalPoints J (fun x ↦ μ x ξ)] p, μ q ξ = μ p ξ := by
  let H := (torusGenerator e (achart V p) (chartAt V p p)).ker
  have hzero (η : H) : torusGenerator e (achart V p) (chartAt V p p) η.val = 0 :=
    η.property
  have hξ : ξ ∈ H := (hw.mem_criticalPoints_torusComponent_iff e μ hm ξ p).mp hcrit
  have hfix := torusIsotropy.smul_eq_self e H hh (achart V p) (mem_chart_source _ p) hzero
  obtain ⟨c, hcp, hc0, he, hω, -⟩ :=
    hw.exists_equivariant_darbouxChart_subgroup e (torusIsotropy e H) hh hp hfix
  obtain ⟨r, hr, -, hq⟩ :=
    hw.moment_quadratic_of_equivariant_chart_ball e hh p H hzero μ hm c hcp hc0 he hω
  refine eventuallyEq_on_criticalPoints_of_darboux
    ((hw.contMDiff_component e μ hm ξ).mdifferentiable one_ne_zero) c hcp hc0
    ((torusLinearization e hh p H ⟨ξ, hξ⟩).restrictScalars ℝ)
    (w.val (achart V p) (chartAt V p p)) ?_
  filter_upwards [Metric.ball_mem_nhds _ hr] with v hv
  exact hq v hv ⟨ξ, hξ⟩

/-- Every bounded interval contains only finitely many critical values
of a proper component of the moment map. -/
theorem finite_criticalValues_torusComponent_inter_Icc
    (hproper : IsProperMap (fun x ↦ μ x ξ)) (a b : ℝ) :
    ((fun x ↦ μ x ξ) '' criticalPoints J (fun x ↦ μ x ξ) ∩ Icc a b).Finite :=
  finite_image_inter_of_locally_constant hproper
    (isClosed_criticalPoints (hw.contMDiff_component e μ hm ξ))
    (hw.eventuallyEq_on_criticalPoints_torusComponent e hh hp μ hm ξ) isCompact_Icc

/-- All sufficiently small positive levels of a proper Hamiltonian
component are regular. The value zero may itself be critical. -/
theorem exists_pos_forall_isRegularValue_torusComponent
    (hproper : IsProperMap (fun x ↦ μ x ξ)) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, IsRegularValue J 𝓘(ℝ) (fun x ↦ μ x ξ) t :=
  exists_gt_forall_isRegularValue_of_locally_constant hproper
    (hw.contMDiff_component e μ hm ξ)
    (hw.eventuallyEq_on_criticalPoints_torusComponent e hh hp μ hm ξ) 0

end LeanGeometry.Kahler.IsPositiveForm
