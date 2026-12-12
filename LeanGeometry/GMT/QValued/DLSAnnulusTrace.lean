module

public import LeanGeometry.GMT.QValued.DLSAnnulusBlend
public import LeanGeometry.GMT.QValued.DLSRadialComparison
import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import LeanGeometry.GMT.QValued.DLSComplexFilling

/-!
# The two boundary traces of the annular competitor
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n N Q : ℕ} {a R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Y" => Source N
local notation "Z" => Sym (Source n) Q
variable {x : Source (d+1)} {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}

/-- Assemble boundary data parametrized by unit direction. The prescribed
inner radius is a, and the outer radius is determined by the annular domain. -/
@[expose] def dlsAnnulusData (x : X) (a : ℝ) (f g : S → Z) (y : X) : Z := by
  classical
  exact if dist y x = a then f (dlsDirection x y) else g (dlsDirection x y)

/-- To check the annular trace it suffices to test the density limit on
each of the two spheres for almost every polar direction. -/
theorem dls_annulus_trace_of_density (ha : 0 < a) (hR : a < R) {u : X → Z}
    (hu : MemMetricSobolev (dlsAnnulus x a R) 2 u)
    (ht : ∀ r : ℝ, 0 < r → r = a ∨ r = R → ∀ᵐ θ : S ∂σ,
      Tendsto u (dlsInteriorDensity (dlsAnnulus x a R) (x + r • θ.val))
        (𝓝 (dlsAnnulusData x a f g (x + r • θ.val)))) :
    HasSobolevTrace (dlsAnnulus x a R) u (dlsAnnulusData x a f g) := by
  have hb : Bornology.IsBounded (dlsAnnulus x a R : Set X) := isBounded_ball.subset sdiff_subset
  rw [← hasSobolevTraceAt_two]
  apply (hasSobolevTraceAt_iff_density (dls_annulus_lipschitz x ha hR) hb hu).mpr
  apply ae_restrict_of_ae_restrict_of_subset (dls_annulus_frontier_subset x ha hR)
  rw [ae_restrict_union_iff]
  have he (r : ℝ) (hr : 0 < r) (he : r = a ∨ r = R) := dls_ae_boundary_of_spheres x hr
    (P := fun y => Tendsto u (dlsInteriorDensity (dlsAnnulus x a R) y)
      (𝓝 (dlsAnnulusData x a f g y))) (ht r hr he)
  have hin := he _ ha (Or.inl rfl)
  have hout := he _ (ha.trans hR) (Or.inr rfl)
  simp only [dlsBoundaryMeasure,Opens.coe_mk,frontier_ball x ha.ne',
    frontier_ball x (ha.trans hR).ne'] at hin hout
  exact ⟨hout,hin⟩

theorem dls_annulus_blend_trace (ha : 0 < a) (hR : a < R)
    {ξ : Z → Y} {ρ : Y → Z} (hξ : LipschitzWith 1 ξ) {K : ℝ≥0}
    (hρ : LipschitzWith K ρ) (hleft : Function.LeftInverse ρ ξ)
    (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g) (T : Z)
    (hu : MemMetricSobolev (dlsAnnulus x a R) 2 (dlsAnnulusBlend a R x ξ ρ f g T)) :
    HasSobolevTrace (dlsAnnulus x a R) (dlsAnnulusBlend a R x ξ ρ f g T)
      (dlsAnnulusData x a f g) := by
  apply dls_annulus_trace_of_density ha hR hu
  intro r hr he
  have h : IsDLSShell x a R (dlsAnnulus x a R) := IsDLSShell.annulus _ ha.le hR
  filter_upwards [h.radial_density hr he hf,h.radial_density hr he hg] with θ h₁ h₂
  let l := dlsInteriorDensity (dlsAnnulus x a R) (x + r • θ.val)
  have hd : Tendsto (dist · x) l (𝓝 r) := by
    have hh : Continuous (dist · x) := continuous_id.dist continuous_const
    have hl := hh.continuousAt.tendsto.mono_left
      (dlsInteriorDensity_le_nhds (dlsAnnulus x a R) (x + r • θ.val))
    rwa [dls_dist_polar x hr.le θ] at hl
  have hA : ContinuousAt (dlsInnerWeight (d+1) a R) r := by
    unfold dlsInnerWeight
    have hw := (sub_pos.mpr hR).ne'
    fun_prop (disch := positivity)
  have hB : ContinuousAt (dlsOuterWeight a R) r := by unfold dlsOuterWeight; fun_prop
  have h₃ : Tendsto (fun _ : X => ξ T) l (𝓝 (ξ T)) := tendsto_const_nhds
  have h₄ := (hξ.continuous.continuousAt.tendsto.comp h₁).sub h₃
  have h₅ := (hξ.continuous.continuousAt.tendsto.comp h₂).sub h₃
  have hlim := hρ.continuous.continuousAt.tendsto.comp
    ((h₃.add ((hA.tendsto.comp hd).smul h₄)).add ((hB.tendsto.comp hd).smul h₅))
  have hv : ρ (ξ T + dlsInnerWeight (d+1) a R r • (ξ (f θ) - ξ T) +
      dlsOuterWeight a R r • (ξ (g θ) - ξ T)) = dlsAnnulusData x a f g (x + r • θ.val) := by
    have hw := (sub_pos.mpr hR).ne'
    simp only [dlsAnnulusData,dls_dist_polar x hr.le θ,dls_direction_polar x hr θ]
    rcases he with rfl|rfl
    · simp [dlsInnerWeight,dlsOuterWeight,div_self ha.ne',div_self hw,hleft _]
    · simp [dlsInnerWeight,dlsOuterWeight,hR.ne',div_self hw,hleft _]
  rw [← hv]
  exact hlim

end LeanGeometry.QValued
