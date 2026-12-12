module

public import LeanGeometry.GMT.QValued.DLSSphereMeasure
public import LeanGeometry.GMT.QValued.DLSBoundaryDirichlet
import LeanGeometry.GMT.QValued.DLSHomogeneousMeasure
import LeanGeometry.GMT.QValued.DLSTraceOperator
import LeanGeometry.GMT.QValued.DLSTraceBall
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# Null sets of surface measure and Hausdorff measure

The Hausdorff measure of the sphere is finite by the scalar trace theorem.
Its invariance under orthogonal transformations gives absolute continuity
with respect to the homogeneous measure used in polar coordinates.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TauCeti
open scoped ENNReal Manifold RealInnerProductSpace

variable {n : ℕ}
local notation "X" => Source (n+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

private theorem sphere_dim (n : ℕ) : Fact (Module.finrank ℝ (Source (n+1)) = n+1) :=
  ⟨by simp [Source]⟩
attribute [local instance] sphere_dim
local notation "ρ" => riemannianVolume 𝓘(ℝ, Source n) S
local notation "ν" => (μH[(n:ℝ)] : Measure S)

private theorem spherical_masses (a b : S) (r : ℝ) :
    ν (ball a r) = ν (ball b r) ∧ ρ (ball a r) = ρ (ball b r) := by
  let e := (ℝ ∙ (a.val - b.val))ᗮ.reflection
  have hab : e a.val = b.val := Submodule.reflection_sub (by simp)
  have he : e.unitSphereEquiv ⁻¹' ball b r = ball a r := by
    ext y
    change dist (e.unitSphereEquiv y).val b.val < r ↔ dist y.val a.val < r
    rw [e.coe_unitSphereEquiv_apply,← hab,e.dist_map]
  rw [← he]
  have hi : Isometry e.unitSphereEquiv := Isometry.of_dist_eq fun y z => by
    change dist (e.unitSphereEquiv y).val (e.unitSphereEquiv z).val = dist y.val z.val
    rw [e.coe_unitSphereEquiv_apply,e.coe_unitSphereEquiv_apply,e.dist_map]
  constructor
  · rw [← hi.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
      image_preimage_eq _ e.unitSphereEquiv.surjective]
  · have hm := (e.unitSphereRiemannianIsometry (n := n) (k := n)).measurePreserving_riemannianVolume
    rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry] at hm
    exact hm.measure_preimage measurableSet_ball.nullMeasurableSet

private theorem finite_spherical_hausdorff (n : ℕ) :
    IsFiniteMeasure (μH[(n:ℝ)] : Measure (sphere (0:Source (n+1)) 1)) := by
  let U : TopologicalSpace.Opens (Source (n+1)) := ⟨ball 0 1,isOpen_ball⟩
  have h : IsFiniteMeasure (dlsBoundaryMeasure U) :=
    (IsDLSLipschitzDomain.ball (n := n) 0 1).finite_boundary isBounded_ball
  have hu := measure_lt_top (dlsBoundaryMeasure U) univ
  simp only [dlsBoundaryMeasure,U,TopologicalSpace.Opens.coe_mk,frontier_ball _ one_ne_zero,
    Measure.restrict_apply_univ,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hu
  refine ⟨?_⟩
  rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n)),
    image_univ, Subtype.range_coe]
  exact hu

private theorem ball_positive {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M]
    {μ : Measure M} (a : M) (hμ : μ ≠ 0) (he : ∀ b r, μ (ball b r) = μ (ball a r))
    (r : ℝ) (hr : 0 < r) : 0 < μ (ball a r) := by
  by_contra! h
  have hz (b : M) : μ (ball b r) = 0 := (he b r).trans (nonpos_iff_eq_zero.mp h)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => ball x r)
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion_of_mem x (mem_ball_self hr))
  exact (Measure.measure_univ_pos.mpr hμ).ne' (measure_mono_null ht
    (measure_biUnion_null_iff t.countable_toSet |>.mpr fun x _ => hz x))

variable (n)

theorem dls_hausdorff_ac_toSphere : (μH[(n:ℝ)] : Measure S) ≪ σ := by
  let : IsFiniteMeasure ν := finite_spherical_hausdorff n
  by_cases hz : ν = 0
  · rw [hz]
    exact Measure.AbsolutelyContinuous.zero _
  obtain ⟨c,hc,_,he⟩ := dls_toSphere_eq_smul_riemannianVolume n
  have hρ : ρ ≠ 0 := fun hz' => Measure.toSphere_ne_zero (volume : Measure X)
    (by rw [he,hz',smul_zero])
  obtain ⟨a,_⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_pos.mpr hρ).ne'
  have hν (x : S) (r : ℝ) := (spherical_masses x a r).1
  have hρ' (x : S) (r : ℝ) := (spherical_masses x a r).2
  have heq := dls_homogeneous_measure (μ := ν) a hν hρ'
    (ball_positive a hz hν) (ball_positive a hρ hρ')
  rw [he]
  refine Measure.AbsolutelyContinuous.trans ?_ (Measure.absolutelyContinuous_smul hc)
  refine Measure.AbsolutelyContinuous.trans
    (Measure.absolutelyContinuous_smul (Measure.measure_univ_pos.mpr hρ).ne') ?_
  rw [heq]
  exact Measure.smul_absolutelyContinuous

variable {n} {r : ℝ}

/-- Every property holding for almost every direction holds almost everywhere
for the Hausdorff measure of the boundary of the ball. -/
theorem dls_ae_boundary_of_spheres (x : X) (hr : 0 < r) {P : X → Prop}
    (hp : ∀ᵐ θ : S ∂σ, P (x + r • θ.val)) :
    ∀ᵐ y ∂dlsBoundaryMeasure ⟨ball x r,isOpen_ball⟩, P y := by
  let f (θ : S) := x + r • θ.val
  have hl : LipschitzWith ⟨r,hr.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [f,dist_add_left,dist_smul₀,Real.norm_of_nonneg hr.le]
    exact le_rfl
  have ha : ν {θ | ¬ P (f θ)} = 0 :=
    ae_iff.mp ((dls_hausdorff_ac_toSphere n).ae_le hp)
  have h := hl.hausdorffMeasure_image_le (Nat.cast_nonneg n) {θ | ¬ P (f θ)}
  rw [ha,mul_zero] at h
  change ∀ᵐ y ∂(μH[((n+1:ℕ):ℝ)-1]).restrict (frontier (ball x r)), P y
  rw [ae_iff,Measure.restrict_apply' isClosed_frontier.measurableSet,
    frontier_ball _ hr.ne',Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h)
  intro y hy
  have he : dist y x = r := mem_sphere.mp hy.2
  let θ : S := ⟨r⁻¹ • (y-x), by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm,he,inv_mul_cancel₀ hr.ne']⟩
  have he' : f θ = y := by simp [f, θ, smul_inv_smul₀ hr.ne']
  exact ⟨θ,show ¬ P (f θ) by rw [he']; exact hy.1,he'⟩


variable (n)

private theorem sphere_hausdorff_ne_zero : (μH[(n:ℝ)] : Measure S) ≠ 0 := by
  let H := WithLp 2 (ℝ × Source n)
  have hd : Module.finrank ℝ H = n+1 := by
    unfold H
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Source n)).finrank_eq,Module.finrank_prod,
      Module.finrank_self,finrank_euclideanSpace_fin,add_comm]
  let A : H ≃ₗᵢ[ℝ] X := ((stdOrthonormalBasis ℝ H).reindex (finCongr hd)).repr
  let p (θ : S) := (A.symm θ.val).ofLp.2
  have hl : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro θ ω
    exact (WithLp.dist_snd_le (A.symm θ.val) (A.symm ω.val)).trans_eq (by simp; rfl)
  have hs : ball (0:Source n) 1 ⊆ p '' univ := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa using (mem_ball.mp hx).le
    let z : H := WithLp.toLp 2 (Real.sqrt (1-‖x‖^2),x)
    have hz : A z ∈ sphere (0:X) 1 := by
      rw [mem_sphere,dist_zero_right,A.norm_map,← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        WithLp.prod_norm_sq_eq_of_L2]
      change ‖Real.sqrt (1-‖x‖^2)‖^2 + ‖x‖^2 = _
      rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg x) hx'))]
      ring
    exact ⟨⟨A z,hz⟩,mem_univ _,by simp [p,z]⟩
  have hp : 0 < μH[(n:ℝ)] (ball (0:Source n) 1) := by
    simpa [Source] using measure_ball_pos (μH[Module.finrank ℝ (Source n)]) (0:Source n) one_pos
  intro he
  have h := hl.hausdorffMeasure_image_le (Nat.cast_nonneg n) univ
  rw [he,Measure.coe_zero,Pi.zero_apply,mul_zero] at h
  exact hp.not_ge ((measure_mono hs).trans h)

/-- Reverse absolute continuity, needed to read a Sobolev boundary value
as data for the polar-coordinate height. -/
theorem dls_toSphere_ac_hausdorff : σ ≪ (μH[(n:ℝ)] : Measure S) := by
  let : IsFiniteMeasure ν := finite_spherical_hausdorff n
  obtain ⟨c,_,_,he⟩ := dls_toSphere_eq_smul_riemannianVolume n
  have hρ : ρ ≠ 0 := fun hz => Measure.toSphere_ne_zero (volume : Measure X)
    (by rw [he,hz,smul_zero])
  have hν := sphere_hausdorff_ne_zero n
  obtain ⟨a,_⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_pos.mpr hρ).ne'
  have hn (x : S) (r : ℝ) := (spherical_masses x a r).1
  have hr (x : S) (r : ℝ) := (spherical_masses x a r).2
  have heq := dls_homogeneous_measure (μ := ν) a hn hr
    (ball_positive a hν hn) (ball_positive a hρ hr)
  rw [he]
  refine Measure.AbsolutelyContinuous.trans Measure.smul_absolutelyContinuous ?_
  refine Measure.AbsolutelyContinuous.trans
    (Measure.absolutelyContinuous_smul (Measure.measure_univ_pos.mpr hν).ne') ?_
  rw [← heq]
  exact Measure.smul_absolutelyContinuous

variable {n}

/-- Surface almost-everywhere statements pull back to almost every unit direction. -/
theorem dls_ae_spheres_of_boundary (x : X) (hr : 0 < r) {P : X → Prop}
    (hp : ∀ᵐ y ∂dlsBoundaryMeasure ⟨ball x r,isOpen_ball⟩, P y) :
    ∀ᵐ θ : S ∂σ, P (x + r • θ.val) := by
  let f (θ : S) := x + r • θ.val
  have ha : AntilipschitzWith ⟨r⁻¹,by positivity⟩ f := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro θ ω
    change dist θ.val ω.val ≤ r⁻¹ * dist (x + r • θ.val) (x + r • ω.val)
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hr.le,inv_mul_cancel_left₀ hr.ne']
  change ∀ᵐ y ∂(μH[((n+1:ℕ):ℝ)-1]).restrict (frontier (ball x r)), P y at hp
  rw [ae_iff,Measure.restrict_apply' isClosed_frontier.measurableSet,
    frontier_ball _ hr.ne',Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hp
  rw [ae_iff]
  apply dls_toSphere_ac_hausdorff n
  have hh := ha.hausdorffMeasure_preimage_le (Nat.cast_nonneg n) ({y | ¬ P y} ∩ sphere x r)
  rw [hp,mul_zero] at hh
  have hs : {θ : S | ¬ P (x + r • θ.val)} ⊆ f ⁻¹' ({y | ¬ P y} ∩ sphere x r) :=
    fun θ hθ => ⟨hθ,by simp [f,norm_smul,Real.norm_of_nonneg hr.le]⟩
  exact measure_mono_null hs (nonpos_iff_eq_zero.mp hh)

end LeanGeometry.QValued
