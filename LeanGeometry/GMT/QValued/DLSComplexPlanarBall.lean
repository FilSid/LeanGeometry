module

public import LeanGeometry.GMT.QValued.DLSComplexScaling
import LeanGeometry.GMT.QValued.DLSJoinTrace
import LeanGeometry.GMT.QValued.DLSTraceBall

/-! # DLS Proposition 3.10 for arbitrary planar disks

The energy is invariant under dilation of the disk. The boundary arc
length differential is r dθ and the tangential derivative is r⁻¹ times
the angular derivative. Transfer of the actual Sobolev trace follows by
a change of variables on all interior ball averages.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal Topology NNReal
attribute [local instance] matchingMetric

variable {m Q n : ℕ} {r : ℝ} {E : Type*} [NormedAddCommGroup E]
local notation "𝔹" => (ball (0:Source 2) 1)

theorem dlsZoom_average (c : Source m) (hr : 0 < r) (U : Set (Source m)) (g : Source m → ℝ) :
    (⨍ y in dlsZoom c hr ⁻¹' U, g (dlsZoom c hr y)) = ⨍ x in U, g x := by
  have he := dlsZoom_measure c hr U
  have hm := congrArg (fun μ : Measure (Source m) => μ univ) he
  simp only [(dlsZoom c hr).measurableEmbedding.map_apply,preimage_univ,Measure.smul_apply,
    smul_eq_mul] at hm
  rw [average_eq,average_eq,measureReal_def,measureReal_def,hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),dlsZoom_integral]
  simp only [Homeomorph.apply_symm_apply,smul_eq_mul,mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ (by positivity : r^m ≠ 0)]

theorem dlsZoom_symm_lipschitz (c : Source m) (hr : 0 < r) :
    LipschitzWith ⟨r,hr.le⟩ (dlsZoom c hr).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dlsZoom_symm,dlsZoom_symm,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]
  exact le_rfl

section Similarity

theorem dlsZoom_boundary_ae (c : Source (m+1)) (hr : 0 < r) {P : Source (m+1) → Prop}
    (hp : ∀ᵐ x ∂dlsBoundaryMeasure (dlsUnitBall (Source (m+1))), P x) :
    ∀ᵐ x ∂dlsBoundaryMeasure ⟨ball c r,isOpen_ball⟩, P (dlsZoom c hr x) := by
  let S := {x | ¬ P x} ∩ frontier (ball (0:Source (m+1)) 1)
  have hd : (0:ℝ) ≤ (m+1:ℕ) - (1:ℝ) := by simp
  change ∀ᵐ x ∂(μH[(m+1:ℕ)-(1:ℝ)]).restrict (frontier (ball (0:Source (m+1)) 1)), P x at hp
  change ∀ᵐ x ∂(μH[(m+1:ℕ)-(1:ℝ)]).restrict (frontier (ball c r)), P (dlsZoom c hr x)
  rw [ae_iff,Measure.restrict_apply' isClosed_frontier.measurableSet] at hp ⊢
  have hi := (dlsZoom_symm_lipschitz c hr).hausdorffMeasure_image_le hd S
  change μH[(m+1:ℕ)-(1:ℝ)] S = 0 at hp
  rw [hp,mul_zero] at hi
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp hi)
  intro x hx
  refine ⟨dlsZoom c hr x,⟨hx.1,?_⟩,(dlsZoom c hr).symm_apply_apply x⟩
  change x ∈ dlsZoom c hr ⁻¹' frontier (ball (0:Source (m+1)) 1)
  rw [Homeomorph.preimage_frontier,dlsZoom_preimage_unit]
  exact hx.2

theorem dlsZoom_ball_average (c x : Source (m+1)) (hr : 0 < r) (s : ℝ) (g : Source (m+1) → ℝ) :
    (⨍ y in ball x s ∩ ball c r, g (dlsZoom c hr y)) =
      ⨍ y in ball (dlsZoom c hr x) (s/r) ∩ (ball (0:Source (m+1)) 1), g y := by
  rw [← dlsZoom_average c hr (ball (dlsZoom c hr x) (s/r) ∩ (ball (0:Source (m+1)) 1)) g,preimage_inter,dlsZoom_preimage_ball,dlsZoom_preimage_unit]

variable {f a : Source (m+1) → Sym E Q}

/-- Sobolev traces on any positive-dimensional ball transform by the same similarity. -/
theorem HasSobolevTrace.zoom_disk [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ht : HasSobolevTrace (dlsUnitBall (Source (m+1))) f a)
    {D : ℝ} (hf : HasDirichletEnergy (ball (0:Source (m+1)) 1) f D) (c : Source (m+1)) (hr : 0 < r) :
    HasSobolevTrace ⟨ball c r,isOpen_ball⟩ (f ∘ dlsZoom c hr) (a ∘ dlsZoom c hr) := by
  have he := (hf.zoom c hr).1
  rw [dlsZoom_preimage_unit] at he
  apply HasSobolevTrace.of_probe_averages (IsDLSLipschitzDomain.ball (n:=m) c r) isBounded_ball he
  intro T
  constructor
  · intro z ρ _
    let : IsFiniteMeasure (volume.restrict (ball c r)) :=
      isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
    exact IntegrableOn.mono_set ((he.probe_memLp T).integrable (by norm_num)) inter_subset_right
  · filter_upwards [dlsZoom_boundary_ae c hr (ht.2.2 T).2] with x hx
    have hs : Tendsto (fun s => s / r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [zero_div,id_eq] using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).div_const r
      · filter_upwards [self_mem_nhdsWithin] with y hy using div_pos hy hr
    apply (hx.comp hs).congr'
    exact Eventually.of_forall fun s =>
      (dlsZoom_ball_average c x hr s (fun y => matchingDist (f y) T)).symm

end Similarity

variable {f a : Source 2 → Sym E Q}

/-- Intrinsic circle energy in arclength coordinates on ∂B(c,r).
The least angular speed is divided by r before squaring and integrated
against r dθ. -/
@[expose] def HasPlanarBoundaryEnergy (c : Source 2) (r : ℝ)
    (a : Source 2 → Sym E Q) (D : ℝ) : Prop :=
  0 < r ∧ ∃ B, IsCircleSobolev 2 (fun t => a (c + r • dlsUnitCircle t)) ∧
    IsLeastIntervalSobolevBound 0 (2 * Real.pi) 2 (fun t => a (c + r • dlsUnitCircle t)) B ∧
    D = ∫ t in Icc 0 (2 * Real.pi), r * (B t / r)^2

theorem hasPlanarBoundaryEnergy_iff {D : ℝ} {c : Source 2} (hr : 0 < r) :
    HasPlanarBoundaryEnergy c r a D ↔
      HasCircleEnergy (fun t => a (c + r • dlsUnitCircle t)) (r * D) := by
  have he (B : ℝ → ℝ) :
      (∫ t in Icc 0 (2 * Real.pi), r * (B t / r)^2) =
        r⁻¹ * ∫ t in Icc 0 (2 * Real.pi), B t ^ 2 := by
    simp_rw [show ∀ t, r * (B t / r)^2 = r⁻¹ * B t ^ 2 from fun t => by field_simp]
    rw [integral_const_mul]
  constructor
  · rintro ⟨_,B,hc,hB,rfl⟩
    exact ⟨hc,B,hB,by rw [he,mul_inv_cancel_left₀ hr.ne']⟩
  · rintro ⟨hc,B,hB,hD⟩
    exact ⟨hr,B,hc,hB,by rw [he,← hD,inv_mul_cancel_left₀ hr.ne']⟩

/-- DLS Proposition 3.10, (3.19) with C(2) = Q for every center and radius. -/
theorem dls_proposition_3_10_planar [NeZero n] {F g : Source 2 → Sym (Source n) Q}
    {c : Source 2} {d D : ℝ} (hQ : 0 < Q)
    (hm : IsDirMinimizing ⟨ball c r,isOpen_ball⟩ F) (hf : HasDirichletEnergy (ball c r) F d)
    (ht : HasSobolevTrace ⟨ball c r,isOpen_ball⟩ F g)
    (hg : HasPlanarBoundaryEnergy c r g D) : d ≤ Q * r * D := by
  have hr := hg.1
  obtain ⟨v,e,hv,hv',hb,hle⟩ := dls_planar_competitor hQ ((hasPlanarBoundaryEnergy_iff hr).mp hg)
  obtain ⟨d',hd',hmin⟩ := hm
  rw [hf.unique hd',mul_assoc]
  have hw := hv.zoom_disk c hr
  refine (hmin _ e hw ?_).trans hle
  apply ((IsDLSLipschitzDomain.ball (n:=1) c r).sameTrace_iff isBounded_ball hw.1 hf.1
    (hv'.zoom_disk hv c hr) ht).mpr
  filter_upwards [dls_ae_frontier ⟨ball c r,isOpen_ball⟩] with x hx
  have he : dlsZoom c hr x ∈ frontier 𝔹 := by
    change x ∈ dlsZoom c hr ⁻¹' frontier 𝔹
    rw [Homeomorph.preimage_frontier,dlsZoom_preimage_unit]
    exact hx
  rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at he
  obtain ⟨t,ht',he'⟩ := dlsUnitCircle_surj he
  rw [Function.comp_apply,← he',hb t ht',he',← dlsZoom_symm c hr,Homeomorph.symm_apply_apply]

end LeanGeometry.QValued
