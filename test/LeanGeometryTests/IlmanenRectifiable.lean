module

import LeanGeometry.Ilmanen1995.EveryWeakAreaBlowup
import LeanGeometry.Ilmanen1995.StrongTangentAreaDensity
import LeanGeometry.Ilmanen1995.WeakLimitHausdorffArea
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Testing the geometric tangent and the negative-time evolution -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "mod" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

section

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold mod ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

example
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) :
    ∃ (A : Set E) (θ : E → ℝ) (τ : A → SurfacePlane E),
      let ν := (μHE[2] : Measure E).restrict A
      let ιA : A → E := Subtype.val
      IsCountablySurfaceRectifiable (surfaceVarifoldMass W).support ∧
      (∀ᵐ y : A ∂ν.comap ιA, HasApproximateSurfaceTangent ν (ιA y) (τ y)) ∧
      W = (((ν.withDensity (fun y ↦ ENNReal.ofReal (θ y))).comap ιA).map
        (fun y ↦ (ιA y,τ y))) := by
  obtain ⟨A,θ,τ,_,_,_,_,_,_,_,hs,_,_,_,_,ht,_,he⟩ :=
    exists_surfaceTangentGraph_of_vague_unit_defect S W hV hDef hW
  exact ⟨A,θ,τ,hs,ht.mono fun _ h ↦ h.1,he⟩

example {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {x : E} {P : SurfacePlane E}
    (ht : HasStrongSurfaceTangent μ.support x P)
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) (hm : surfaceVarifoldMass W = μ)
    {θ : ℝ} (hp : 0 < θ)
    (hd : Tendsto (fun r ↦ μ.real (Metric.ball x r) / (Real.pi * r^2)) (𝓝[>] 0) (𝓝 θ)) :
    VagueMeasureTendsto (fun r ↦ parabolicAreaRescale x r μ) (𝓝[>] 0)
      (ENNReal.ofReal θ • (μHE[2] : Measure E).restrict {y | P.val y = y}) := by
  subst μ
  exact ht.vague_tendsto_area_of_weakStaticShrinker hW hp hd

example (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsStationarySurfaceVarifold W) (L : Submodule ℝ E) (hL : Module.finrank ℝ L = 2)
    (hs : (surfaceVarifoldMass W).support ⊆ L) {θ : ℝ}
    (hm : surfaceVarifoldMass W (Metric.ball 0 1) = ENNReal.ofReal (Real.pi * θ)) :
    surfaceVarifoldMass W = ENNReal.ofReal θ • ((μHE[2] : Measure E).restrict L) :=
  hW.mass_eq_plane_of_support_subset L hL hs hm

example
    [LocallyCompactSpace M]
    {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : 0 < T) (hWin : Ico 0 T ⊆ I)
    (a : ℕ → OpenPartialHomeomorph M Plane) (hCover : (⋃ j, (a j).source) = univ)
    (hChart : ∀ j, ContMDiffOn mod mod ∞ (a j).symm (a j).target)
    (ha : ∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source)
    (p : ℕ → Plane → M) (hp : ∀ j, Measurable (p j))
    (hInv : ∀ j, EqOn (p j) (a j).symm (a j).target)
    (F : ℝ × M → E) (hFM : Measurable F)
    (hTrack : ∀ b ∈ Ico 0 T, IsProperMap (fun q : Icc (0 : ℝ) b × M ↦ (q.1, F (q.1, q.2))))
    (hF : ∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target))
    (hFrame : ∀ l z, z ∈ I ×ˢ (a l).target →
      LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i)))
    (hFlow : ∀ l z, z ∈ Ico 0 T ×ˢ (a l).target →
      fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
        chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2)
    (μ : ℝ → Measure M) (hμ : ∀ s ∈ Ico 0 T, ∀ l, (μ s).restrict (a l).source =
      (volume.withDensity (coareaAreaDensity (fun z ↦ F (s,p l z)) (a l).target)).map (p l))
    {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ x : E, ∀ q > 0,
      μ 0 {m | ‖F (0,m) - x‖ < q} ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T) (fun t ↦ (μ t).map (fun x ↦ F (t,x))) y T ν) :
    ∃ P : ℝ → E → SurfacePlane E, Measurable (uncurry P) ∧ ∀ t < 0,
      let H (x : E) := weakShrinkerLiftedMeanCurvature t (x,P t x)
      (∀ᵐ x ∂ν t, ∃ b : ℝ, 0 < b ∧ VagueMeasureTendsto
        (fun r ↦ parabolicAreaRescale x r (ν t)) (𝓝[>] 0) (ENNReal.ofReal b • (P t x).area)) ∧
      (∀ Y : E → E, ContDiff ℝ 1 Y → HasCompactSupport Y →
        (∫ x, surfaceVarifoldDivergence Y (x,P t x) ∂ν t) = -(∫ x, ⟪H x,Y x⟫_ℝ ∂ν t)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        HasDerivAt (fun s ↦ ∫ x, φ x ∂ν s)
          (∫ x, fderiv ℝ φ x (H x) - φ x * ‖H x‖^2 ∂ν t) t := by
  obtain ⟨_,_,_,_,P,_,_,_,_,hP,ht⟩ :=
    IsWeakAreaBlowupAt.exists_rectifiable_weakStaticSurfaceShrinker hI hT hWin a hCover
      hChart ha p hp hInv F hFM hTrack hF hFrame hFlow μ hμ hD hInitial y hWeak
  refine ⟨P,hP,fun t ht0 ↦ ?_⟩
  obtain ⟨_,_,_,htan,_,_,_,hvar,hder⟩ := ht t ht0
  exact ⟨htan.mono fun _ h ↦ ⟨_,h.1,h.2.1⟩,fun Y hY hc ↦ (hvar Y hY hc).2.2,
    fun φ hφ hc ↦ (hder φ hφ hc).2⟩

example
    {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    {ν : ℝ → Measure E} {θ : E → ℝ} {P : ℝ → E → SurfacePlane E}
    (he : HasRectifiableShrinkerEvolution W ν θ P) (hW : IsWeakStaticSurfaceShrinker W)
    {u v : ℝ} (huv : u ≤ v) (hv : v < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let H (s : ℝ) (x : E) := weakShrinkerLiftedMeanCurvature s (x,P s x)
    let R (s : ℝ) := ∫ x, fderiv ℝ φ x (H s x) - φ x * ‖H s x‖^2 ∂ν s
    ContinuousOn R (Icc u v) ∧ IntervalIntegrable R volume u v ∧
      (∫ x, φ x ∂ν v) = (∫ x, φ x ∂ν u) + ∫ s in u..v, R s :=
  he.intervalIntegral_mass hW huv hv hφ hφc

example (p : SurfacePlane E) :
    IsFiniteMeasureOnCompacts p.area ∧ p.area (Metric.ball 0 1) = ENNReal.ofReal Real.pi :=
  ⟨p.isFiniteMeasureOnCompacts_area,by simpa using p.area_ball zero_le_one⟩

example {A : Set E} (hm : MeasurableSet A)
    [IsFiniteMeasureOnCompacts ((μHE[2] : Measure E).restrict A)]
    (ht : ∀ x ∈ A, ∃ P, HasStrongSurfaceTangent A x P) :
    let ν := (μHE[2] : Measure E).restrict A
    IsCountablySurfaceRectifiable A ∧
    (∀ᵐ x ∂ν, Tendsto (fun r ↦ ν.real (Metric.ball x r) / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 1)) ∧
    ∀ K : ℝ, 1 < K → ∃ (ι : Type) (_ : Countable ι) (B : ι → Set E) (L : ι → Submodule ℝ E),
      (⋃ i, B i) = A ∧ ∀ i, MeasurableSet (B i) ∧ Module.finrank ℝ (L i) = 2 ∧
        ∀ x ∈ B i, ∀ y ∈ B i, dist x y ≤ K * dist ((L i).orthogonalProjectionOnto x)
          ((L i).orthogonalProjectionOnto y) :=
  ⟨isCountablySurfaceRectifiable_of_strong_tangent hm ht,
    ae_unit_area_density_of_strong_tangent hm ht,
    fun _ hK ↦ exists_countable_projection_patches_of_strong_tangent hm ht hK⟩

example {μ ν : Measure E} [ν.Regular] {x y : E} {P : SurfacePlane E}
    (h : HasStrongSurfaceTangent μ.support x P)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hz : Tendsto r atTop (𝓝 0))
    (hv : VagueMeasureTendsto (fun j ↦ parabolicAreaRescale x (r j) μ) atTop ν)
    (hy : y ∈ ν.support) : P.val y = y :=
  h.projection_eq_of_vague_rescale hr hz hv hy

example {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {x : E} {θ : ℝ} (hp : 0 < θ)
    (hd : Tendsto (fun r ↦ (surfaceVarifoldMass W).real (Metric.ball x r) / (Real.pi * r^2))
      (𝓝[>] 0) (𝓝 θ)) {P Q : SurfacePlane E}
    (ht : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x P)
    (ht' : HasStrongSurfaceTangent (surfaceVarifoldMass W).support x Q) :
    P = Q ∧ VagueMeasureTendsto (fun r ↦ parabolicSurfaceVarifoldRescale x r W) (𝓝[>] 0)
      ((ENNReal.ofReal θ • P.area).map (fun z ↦ (z,P))) :=
  ⟨ht.unique_of_weakStaticShrinker hW hp hd ht',
    ht.vague_tendsto_plane_of_weakStaticShrinker hW hp hd⟩

example
    (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E))
    [IsFiniteMeasureOnCompacts W]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun j ↦ (S j).defectLIntegral 1 R) atTop (𝓝 0))
    (hW : IsWeakStaticSurfaceShrinker W) :
    let μ := surfaceVarifoldMass W
    μ ≪ (μHE[2] : Measure E) ∧ ((μHE[2] : Measure E).restrict μ.support) ≪ μ ∧
    (∀ᵐ q ∂W, HasStrongSurfaceTangent μ.support q.1 q.2) ∧
    ∃ (A : Set E) (τ : A → SurfacePlane E), MeasurableSet A ∧ Measurable τ ∧
      (∀ᵐ x ∂μ, x ∈ A) ∧
      W = (μ.comap (Subtype.val : A → E)).map (fun y ↦ (y.val,τ y)) := by
  obtain ⟨A,τ,hA,hτ,_,hf,_,he⟩ :=
    exists_measurable_strongTangent_of_vague_unit_defect S W hV hDef hW
  exact ⟨hW.mass_absolutelyContinuous_area,(support_area_of_vague_unit_defect S W hV hDef).2,
    ae_strongSurfaceTangent_of_vague_unit_defect S W hV hDef hW,A,τ,hA,hτ,hf,he⟩

example [Nonempty (SurfacePlane E)] {W : Measure (SurfaceVarifoldPoint E)}
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ) :
    ∃ P : ℝ → E → SurfacePlane E, Measurable (uncurry P) ∧ ∀ t < 0,
      let V := weakShrinkerDilatedVarifold W t
      V = (surfaceVarifoldMass V).map (fun y ↦ (y,P t y)) := by
  obtain ⟨P,hP,ht⟩ := hg.exists_dilated_tangent_field
  exact ⟨P,hP,fun t h ↦ (ht t h).1⟩

example [Nonempty (SurfacePlane E)] {W : Measure (SurfaceVarifoldPoint E)}
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E}
    (hg : HasSurfaceTangentGraph W A θ τ) (hW : IsWeakStaticSurfaceShrinker W)
    {ν : ℝ → Measure E}
    (hm : ∀ t < 0, surfaceVarifoldMass (weakShrinkerDilatedVarifold W t) = ν t) :
    ∃ P, HasRectifiableShrinkerEvolution W ν θ P :=
  hg.exists_rectifiableShrinkerEvolution hW hm

end

namespace NonzeroExample

private noncomputable def L : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
private noncomputable def X (z : ℝ × Plane) := L z.2


private theorem unit_rescale {r : ℝ} (hr : 0 < r) :
    parabolicAreaRescale (0:ℂ) r volume = volume := by
  simp only [parabolicAreaRescale,sub_zero]
  rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'),Complex.finrank_real_complex,
    smul_smul, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
    mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_smul]

private theorem weak :
    IsWeakAreaBlowupAt (Ico 0 1) (fun _ ↦ (volume : Measure Plane).map L) (0:ℂ) 1
      (fun _ ↦ volume) := by
  obtain ⟨s,_,hs,hz⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have he : (volume : Measure Plane).map L = volume :=
    Complex.volume_preserving_equiv_real_prod.symm.map_eq
  rw [he]
  refine ⟨s,hs,hz,?_⟩
  intro t ht
  have ht0 : t < 0 := ht
  refine ⟨inferInstance,inferInstance,?_,?_⟩
  · have hlim : Tendsto (fun i ↦ 1 + s i ^ 2 * t) atTop (𝓝 1) := by
      simpa using ((hz.pow 2).mul_const t).const_add 1
    filter_upwards [hlim.eventually_const_lt zero_lt_one] with j hj
    exact ⟨hj.le,by linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos (hs j)) ht0]⟩
  · intro f _ _
    apply tendsto_const_nhds.congr'
    filter_upwards with j
    rw [parabolicAreaFlowRescale,unit_rescale (hs j)]

private theorem basis_eq : (fun i ↦ L (frame i)) = ⇑Complex.orthonormalBasisOneI := by
  rw [Complex.coe_orthonormalBasisOneI]
  apply funext
  rw [Fin.forall_fin_two]
  simp [L,Complex.equivRealProdCLM_symm_apply]

private theorem area :
    (volume : Measure Plane).restrict univ =
      (volume.withDensity (coareaAreaDensity L univ)).map id := by
  have hd (z : Plane) : surfaceDensity L frame z = 1 := by
    simp only [surfaceDensity,L.hasFDerivAt.fderiv,ContinuousLinearEquiv.coe_coe,basis_eq,
      Matrix.gram_eq_one_iff_orthonormal.mpr Complex.orthonormalBasisOneI.orthonormal,
      Matrix.det_one,Real.sqrt_one]
  simp only [coareaAreaDensity,indicator_univ,Measure.restrict_univ,hd,ENNReal.ofReal_one,
    ← Pi.one_def,withDensity_one,Measure.map_id]

private theorem disk (x : ℂ) (r : ℝ) (hr : 0 < r) :
    (volume : Measure ℂ) (Metric.ball x r) = ENNReal.ofReal (Real.pi*r^2) := by
  rw [Complex.volume_ball,ENNReal.ofReal_mul Real.pi_nonneg,ENNReal.ofReal_pow hr.le,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

private theorem initial (x : ℂ) (r : ℝ) (hr : 0 < r) :
    volume {m | ‖X (0,m) - x‖ < r} ≤ ENNReal.ofReal (1 * Real.pi * r^2) := by
  have he : {m | ‖X (0,m) - x‖ < r} = L ⁻¹' Metric.ball x r := by
    ext m
    simp [Metric.mem_ball,X,dist_eq_norm]
  have hv : volume (L ⁻¹' Metric.ball x r) = volume (Metric.ball x r) :=
    Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
  rw [he,hv,disk _ _ hr,one_mul]

-- The weak blowup witness and every source assumption are built here.
-- The returned density must be one at every point of the plane.
set_option maxHeartbeats 1200000 in
example :
    ∃ (W : Measure (SurfaceVarifoldPoint ℂ)) (A : Set ℂ) (τ : A → SurfacePlane ℂ)
      (P : ℝ → ℂ → SurfacePlane ℂ), W ≠ 0 ∧ HasSurfaceTangentGraph W A (fun _ ↦ 1) τ ∧
      HasRectifiableShrinkerEvolution W (fun _ ↦ volume) (fun _ ↦ 1) P := by
  let a : ℕ → OpenPartialHomeomorph Plane Plane := fun _ ↦ OpenPartialHomeomorph.refl Plane
  let L' := L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  have hd (z : ℝ × Plane) : fderiv ℝ X z = L' := L'.fderiv
  have hframe (z : ℝ × Plane) : LinearIndependent ℝ (fun i ↦ fderiv ℝ X z (0,frame i)) := by
    rw [hd]
    change LinearIndependent ℝ (fun i ↦ L (frame i))
    rw [basis_eq]
    exact Complex.orthonormalBasisOneI.orthonormal.linearIndependent
  have hflow (z : ℝ × Plane) :
      fderiv ℝ X z (1,0) = chartMeanCurvatureVector L frame z.2 := by
    rw [hd]
    change L 0 = _
    have hD : fderiv ℝ L = fun _ ↦ L.toContinuousLinearMap :=
      funext fun _ ↦ L.hasFDerivAt.fderiv
    simp [chartMeanCurvatureVector,hD]
  obtain ⟨W,A,θ,τ,P,_,hm,_,hg,hP⟩ :=
    IsWeakAreaBlowupAt.exists_rectifiable_weakStaticSurfaceShrinker
      isOpen_univ zero_lt_one (subset_univ _) a (by simp [a,iUnion_const])
      (fun _ ↦ contMDiff_id.contMDiffOn) (fun _ _ ↦ contDiff_id.contDiffOn)
      (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ _ _ ↦ rfl)
      X L'.continuous.measurable (fun _ _ ↦ isProperMap_id.prodMap L.toHomeomorph.isProperMap)
      (fun _ ↦ L'.contDiff.contDiffOn)
      (fun _ z _ ↦ hframe z) (fun _ z _ ↦ hflow z)
      (fun _ ↦ volume) (fun _ _ _ ↦ area) zero_le_one initial 0
      (ν := fun _ ↦ volume) weak
  have he : θ = fun _ ↦ 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hθ,_⟩ := hg
    funext x
    apply tendsto_nhds_unique (hθ x).2.2
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    rw [hm,measureReal_def,disk x r hr0,ENNReal.toReal_ofReal (by positivity),
      div_self (by positivity)]
  have hn : W ≠ 0 := by
    intro hz
    rw [hz,surfaceVarifoldMass,Measure.map_zero] at hm
    have hdisk := disk 0 1 zero_lt_one
    rw [← hm,FunLike.coe_zero,Pi.zero_apply] at hdisk
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < Real.pi * 1^2)).ne' hdisk.symm
  subst θ
  exact ⟨W,A,τ,P,hn,hg,hP⟩

end NonzeroExample

end LeanGeometry.Ilmanen1995
