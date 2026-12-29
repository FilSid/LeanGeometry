module

public import LeanGeometry.Geometry.Kahler.DiracSection
public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
import LeanGeometry.Geometry.Kahler.DiracBochner
import LeanGeometry.Geometry.Kahler.DiracCodifferentialChange
import LeanGeometry.Geometry.Kahler.DiracLeibniz
import LeanGeometry.Geometry.Kahler.DiracLogChange

/-! # The global weighted Dirac operator on smooth polyvectors

The local operator gives compatible representatives on all chart overlaps.
It is complex linear, reverses exterior parity, and annihilates the scalar
unit. No compactness or soliton assumption is needed.
-/

public section
namespace LeanGeometry.Kahler.PolySection
open KAWA Matrix Exterior Filter
open scoped ContDiff Manifold Topology

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)} {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}

local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

/-- Glue smooth polyvectors given only on chart targets, extending by zero outside. -/
@[expose] def ofLocal (hw : IsPositiveForm w) (f : FunR) (u : Chart n X → V → W)
    (hs : ∀ e z, z ∈ e.val.target → ContDiffAt ℝ ∞ (u e) z)
    (hc : ∀ e q z, z ∈ e.val.target → e.val.symm z ∈ q.val.source →
      u q (q.val (e.val.symm z)) =
        lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap) *ᵥ u e z) :
    PolySection hw f :=
  ofCoeff hw f (fun e ↦ e.val.target.indicator (u e)) (by
    refine ⟨fun e z hz ↦ Set.indicator_of_notMem hz _, fun e z hz ↦ ?_, fun e q z hz hq ↦ ?_⟩
    · exact (hs e z hz).congr_of_eventuallyEq
        ((e.val.open_target.eventually_mem hz).mono fun y hy ↦ Set.indicator_of_mem hy _)
    · simp only [Set.indicator_of_mem (q.val.map_source hq), Set.indicator_of_mem hz,
        hc e q z hz hq])

theorem ofLocal_coeff {u : Chart n X → V → W} {hs hc} (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) : (ofLocal hw f u hs hc).coeff e z = u e z :=
  Set.indicator_of_mem hz _

/-- The scalar unit in exterior degree zero. -/
@[expose] def vacuum (hw : IsPositiveForm w) (f : FunR) : PolySection hw f :=
  ofLocal hw f (fun _ _ ↦ Pi.single ∅ 1) (fun _ _ _ ↦ contDiffAt_const) (by
    intro e q z _ _
    rw [mulVec_single_one]
    funext I
    rw [Matrix.col_apply, lift_apply_empty, Pi.single_apply])

theorem vacuum_coeff (hw : IsPositiveForm w) (f : FunR) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) : (vacuum hw f).coeff e z = Pi.single ∅ 1 :=
  ofLocal_coeff e hz

theorem vacuum_mem_grade (hw : IsPositiveForm w) (f : FunR) : vacuum hw f ∈ grade hw f 0 := by
  intro e z hz I hI
  rw [vacuum_coeff hw f e hz, Pi.single_eq_of_ne]
  exact fun h ↦ hI (by rw [h, Finset.card_empty, Nat.zero_mod])

theorem vacuum_ne_zero [Nonempty X] (hw : IsPositiveForm w) (f : FunR) :
    vacuum hw f ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let e : Chart n X := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  intro h
  have he := congrArg (fun u : PolySection hw f ↦ u.coeff e (e.val x) ∅) h
  rw [vacuum_coeff hw f e (e.val.map_source hx), Pi.single_eq_same, coeff_zero] at he
  exact one_ne_zero he

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem dirac_change (u : PolySection hw f) (e q : Chart n X) (z : V)
    (hz : z ∈ e.val.target) (hq : e.val.symm z ∈ q.val.source) :
    polyDirac (metricMatrix w q) (chartLogWeight w f q) (u.coeff q) (q.val (e.val.symm z)) =
      lift (LinearMap.toMatrix' (fderiv ℂ (q.val ∘ e.val.symm) z).toLinearMap) *ᵥ
        polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e) z := by
  obtain ⟨hT, hi, hG, hL⟩ := hw.chartLogWeight_change f e q hz hq
  have ht := q.val.map_source hq
  exact polyDirac_change (H := q.val ∘ e.val.symm) (u := u.coeff e) (v := u.coeff q)
    (hT.of_le (by simp)) hi ((u.smooth e hz).differentiableAt (by simp))
    ((u.smooth q ht).differentiableAt (by simp)) (u.change_eventually e q hz hq)
    hG ((hw.chartLogWeight_smooth f q ht).differentiableAt (by simp)) hL

private def diracFn (u : PolySection hw f) : PolySection hw f :=
  ofLocal hw f (fun e ↦ polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e))
    (fun e _ hz ↦ hw.polyDirac_smooth e hz (hw.chartLogWeight_smooth f e hz) (u.smooth e hz))
    (dirac_change u)

private theorem diracFn_coeff (u : PolySection hw f) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) :
    (diracFn u).coeff e z = polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e) z :=
  ofLocal_coeff e hz

/-- The weighted Dirac operator on smooth polyvectors over a complex manifold. -/
def dirac (hw : IsPositiveForm w) (f : FunR) :
    PolySection hw f →ₗ[ℂ] PolySection hw f where
  toFun := diracFn
  map_add' u v := by
    refine ext fun e z hz ↦ ?_
    rw [coeff_add, Pi.add_apply, Pi.add_apply, diracFn_coeff _ e hz, diracFn_coeff _ e hz,
      diracFn_coeff _ e hz]
    exact polyDirac_add _ _ ((u.smooth e hz).differentiableAt (by simp))
      ((v.smooth e hz).differentiableAt (by simp))
  map_smul' c u := by
    refine ext fun e z hz ↦ ?_
    rw [coeff_smul, Pi.smul_apply, Pi.smul_apply, diracFn_coeff _ e hz, diracFn_coeff _ e hz]
    exact polyDirac_const_smul _ _ c ((u.smooth e hz).differentiableAt (by simp))

/-- Coordinate formula for the global Dirac operator. -/
theorem dirac_coeff (u : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (dirac hw f u).coeff e z = polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e) z :=
  diracFn_coeff u e hz

/-- The second application uses the same local formula on the open target. -/
theorem dirac_sq_coeff (u : PolySection hw f) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    (dirac hw f (dirac hw f u)).coeff e z =
      polyDirac (metricMatrix w e) (chartLogWeight w f e)
        (polyDirac (metricMatrix w e) (chartLogWeight w f e) (u.coeff e)) z := by
  rw [dirac_coeff _ e hz]
  exact polyDirac_congr _ _
    ((e.val.open_target.eventually_mem hz).mono fun _ hy ↦ dirac_coeff u e hy)

/-- The scalar unit is in the kernel for every smooth weight. -/
theorem dirac_vacuum (hw : IsPositiveForm w) (f : FunR) :
    dirac hw f (vacuum hw f) = 0 := by
  refine ext fun e z hz ↦ ?_
  have he : (vacuum hw f).coeff e =ᶠ[𝓝 z] fun _ ↦ Pi.single ∅ 1 :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ vacuum_coeff hw f e hy
  rw [dirac_coeff _ e hz, polyDirac_congr _ _ he, polyDirac_vacuum, coeff_zero]
  rfl

/-- The operator exchanges even and odd sections. -/
theorem dirac_mem_grade {b : ℕ} {u : PolySection hw f} (hu : u ∈ grade hw f b) :
    dirac hw f u ∈ grade hw f ((b + 1) % 2) := by
  intro e z hz I hI
  rw [dirac_coeff _ e hz]
  exact polyDirac_parity _ _
    ((e.val.open_target.eventually_mem hz).mono fun y hy ↦ hu e y hy) I hI

/-- Restrict the operator to sections of one parity. -/
@[expose] def gradeDirac (hw : IsPositiveForm w) (f : FunR) (b : ℕ) :
    ↥(grade hw f b) →ₗ[ℂ] ↥(grade hw f ((b + 1) % 2)) :=
  ((dirac hw f).comp (grade hw f b).subtype).codRestrict _ fun u ↦ dirac_mem_grade u.property

@[simp] theorem gradeDirac_apply (b : ℕ) (u : ↥(grade hw f b)) :
    (gradeDirac hw f b u).val = dirac hw f u.val := rfl

end
end LeanGeometry.Kahler.PolySection
