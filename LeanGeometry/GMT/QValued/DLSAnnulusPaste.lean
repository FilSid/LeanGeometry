module

public import LeanGeometry.GMT.QValued.DLSAnnulusTrace
import LeanGeometry.GMT.QValued.DLSMetricTraceAll
import LeanGeometry.GMT.QValued.DLSEmbeddedTrace
import LeanGeometry.GMT.QValued.DLSComplexFilling
import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSFixedTraceClass
import LeanGeometry.GMT.QValued.DLSMinCompactData
import LeanGeometry.GMT.QValued.DLSJoin
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Joining an inner ball to an annulus

A smooth interpolation of the radial lifts provides a common reference
map with the prescribed traces on both spheres. Two zero-trace variations
then replace the reference map by the desired pieces. The separating
sphere has zero volume, hence the energies add exactly.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace Bornology
open scoped Topology NNReal ContDiff
attribute [local instance] matchingMetric

variable {d n Q : ℕ} {a R H W : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
variable {x : Source (d+1)}
    {f g : sphere (0:Source (d+1)) 1 → Sym (Source n) Q}
    {h w : Source (d+1) → Sym (Source n) Q}

private theorem reference_map [NeZero n] [NeZero Q] (hd : 3 ≤ d+1)
    (ha : 0 < a) (hR : a < R) (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    (x : X) :
    ∃ u : X → Z, MemMetricSobolev (ball x R) 2 u ∧
      HasSobolevTrace ⟨ball x a,isOpen_ball⟩ u (f ∘ dlsDirection x) ∧
      HasSobolevTrace (dlsAnnulus x a R) u (dlsAnnulusData x a f g) ∧
      HasSobolevTrace ⟨ball x R,isOpen_ball⟩ u (g ∘ dlsDirection x) := by
  have hp := ha.trans hR
  let V : Opens X := ⟨ball x R,isOpen_ball⟩
  let A (y : X) := (R^2 - ‖y-x‖^2) / (R^2 - a^2)
  let B (y : X) := 1 - A y
  have hA : ContDiff ℝ ∞ A := (contDiff_const.sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _
  have hB : ContDiff ℝ ∞ B := contDiff_const.sub hA
  obtain ⟨N,K,ξ,ρ,hξ,hρ,hi⟩ := dls_lipschitz_inverse Q n
  have hF : MemMetricSobolev V 2 (f ∘ dlsDirection x) :=
    hf.radial (by omega) (IsDLSShell.ball x hp) (Or.inl hd)
  have hG : MemMetricSobolev V 2 (g ∘ dlsDirection x) :=
    hg.radial (by omega) (IsDLSShell.ball x hp) (Or.inl hd)
  obtain ⟨_,_,_,hf'⟩ := hF
  obtain ⟨_,_,_,hg'⟩ := hG
  obtain ⟨F,hF⟩ := hf'.vectorGradient (Ω:=V) isBounded_ball one_le_two hξ
  obtain ⟨G,hG⟩ := hg'.vectorGradient (Ω:=V) isBounded_ball one_le_two hξ
  let u := ρ ∘ dlsBlend 0 A B (ξ ∘ (f ∘ dlsDirection x)) (ξ ∘ (g ∘ dlsDirection x))
  have hu : MemMetricSobolev V 2 u :=
    ((hF.blend hG isBounded_ball 0 isOpen_univ (subset_univ _)
      hA.contDiffOn hB.contDiffOn).retract isBounded_ball hρ).memMetric one_le_two
  have hlim (U : Opens X) (r : ℝ) (hr : 0 < r)
      (h₁ : ∀ᵐ θ : S ∂σ, Tendsto (f ∘ dlsDirection x)
        (dlsInteriorDensity U (x + r • θ.val)) (𝓝 (f θ)))
      (h₂ : ∀ᵐ θ : S ∂σ, Tendsto (g ∘ dlsDirection x)
        (dlsInteriorDensity U (x + r • θ.val)) (𝓝 (g θ))) :
      ∀ᵐ θ : S ∂σ, Tendsto u (dlsInteriorDensity U (x + r • θ.val))
        (𝓝 (ρ (((R^2 - r^2) / (R^2 - a^2)) • ξ (f θ) +
          (1 - (R^2 - r^2) / (R^2 - a^2)) • ξ (g θ)))) := by
    filter_upwards [h₁,h₂] with θ ht₁ ht₂
    have hl := dlsInteriorDensity_le_nhds U (x + r • θ.val)
    have h₃ := ((hA.continuous.continuousAt.tendsto.mono_left hl).smul
      (hξ.continuous.continuousAt.tendsto.comp ht₁)).add
      ((hB.continuous.continuousAt.tendsto.mono_left hl).smul
        (hξ.continuous.continuousAt.tendsto.comp ht₂))
    have hv : A (x + r • θ.val) = (R^2 - r^2) / (R^2 - a^2) := by
      dsimp [A]
      rw [← dist_eq_norm,dls_dist_polar x hr.le θ]
    simpa only [u,dlsBlend,Function.comp_def,zero_add,sub_zero,B,hv] using
      hρ.continuous.continuousAt.tendsto.comp h₃
  have hne : R^2 - a^2 ≠ 0 := (sub_pos.mpr (pow_lt_pow_left₀ hR ha.le (by decide : 2 ≠ 0))).ne'
  refine ⟨u,hu,?_,?_,?_⟩
  · let H := IsDLSShell.ball x ha
    rw [← hasSobolevTraceAt_two]
    apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n:=d) x a) isBounded_ball
      (hu.mono (ball_subset_ball hR.le))).mpr
    apply dls_ae_boundary_of_spheres x ha
    filter_upwards [hlim ⟨ball x a,isOpen_ball⟩ a ha
      (H.radial_density ha (Or.inr rfl) hf) (H.radial_density ha (Or.inr rfl) hg)] with θ h
    simpa [dls_direction_polar x ha θ,div_self hne,hi _] using h
  · apply dls_annulus_trace_of_density ha hR (hu.mono sdiff_subset)
    intro r hr he
    have H : IsDLSShell x a R (dlsAnnulus x a R) := IsDLSShell.annulus _ ha.le hR
    filter_upwards [hlim (dlsAnnulus x a R) r hr
      (H.radial_density hr he hf) (H.radial_density hr he hg)] with θ h
    simp only [dlsAnnulusData,dls_dist_polar x hr.le θ,dls_direction_polar x hr θ]
    rcases he with rfl|rfl
    · simpa [div_self hne,hi _] using h
    · simpa [hR.ne',hi _] using h
  · let H := IsDLSShell.ball x hp
    rw [← hasSobolevTraceAt_two]
    apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n:=d) x R)
      isBounded_ball hu).mpr
    apply dls_ae_boundary_of_spheres x hp
    filter_upwards [hlim V R hp (H.radial_density hp (Or.inr rfl) hf)
      (H.radial_density hp (Or.inr rfl) hg)] with θ h
    simpa [dls_direction_polar x hp θ,hi _] using h


private theorem energy_split (ha : 0 < a) (hR : a < R)
    {b : Fin (d+1) → X → ℝ} (hb : IsSobolevBound (ball x R) 2 h b) :
    dlsEnergyOn b (ball x R) =
      dlsEnergyOn b (ball x a) + dlsEnergyOn b (dlsAnnulus x a R) := by
  have he : closedBall x a =ᵐ[volume] ball x a := by
    filter_upwards [compl_mem_ae_iff.mpr (volume.addHaar_sphere_of_ne_zero x ha.ne')]
      with y hy
    have hn : dist y x ≠ a := hy
    exact propext (show dist y x ≤ a ↔ dist y x < a from
      ⟨fun h => lt_of_le_of_ne h hn,le_of_lt⟩)
  have hi : dlsEnergyOn b (closedBall x a) = dlsEnergyOn b (ball x a) :=
    setIntegral_congr_set he
  have hs := IsSobolevBound.energy_sdiff (Ω:=⟨ball x R,isOpen_ball⟩) hb
    isClosed_closedBall.measurableSet (closedBall_subset_ball hR) (subset_refl _)
  rw [hi] at hs
  change dlsEnergyOn b (dlsAnnulus x a R) = dlsEnergyOn b (ball x R) -
    dlsEnergyOn b (ball x a) at hs
  linarith

/-- Paste a Sobolev filling on the inner ball to the annulus with the same
inner trace. The outer trace is preserved and the energy is exactly H + W. -/
theorem dls_annulus_paste [NeZero n] [NeZero Q] (hd : 3 ≤ d+1)
    (ha : 0 < a) (hR : a < R) (hf : MemSphereSobolev 2 f) (hg : MemSphereSobolev 2 g)
    (hh : HasDirichletEnergy (ball x a) h H)
    (ht : HasSobolevTrace ⟨ball x a,isOpen_ball⟩ h (f ∘ dlsDirection x))
    (hw : HasDirichletEnergy (dlsAnnulus x a R) w W)
    (hw' : HasSobolevTrace (dlsAnnulus x a R) w (dlsAnnulusData x a f g)) :
    ∃ u : X → Z, HasDirichletEnergy (ball x R) u (H + W) ∧
      HasSobolevTrace ⟨ball x R,isOpen_ball⟩ u (g ∘ dlsDirection x) := by
  let V : Opens X := ⟨ball x R,isOpen_ball⟩
  let U : Opens X := ⟨ball x a,isOpen_ball⟩
  let A := dlsAnnulus x a R
  have hU : U ≤ V := ball_subset_ball hR.le
  have hA : A ≤ V := sdiff_subset
  have hbA : IsBounded (A : Set X) := isBounded_ball.subset sdiff_subset
  have hbU : IsBounded (U : Set X) := isBounded_ball
  obtain ⟨v,hv,htv,hav,hout⟩ := reference_map hd ha hR hf hg x
  obtain ⟨b,hb⟩ := hv.exists_least_bound isOpen_ball isBounded_ball
  have hb' : IsLeastSobolevBound V 2 v b := hb
  have h₁ := ((IsDLSLipschitzDomain.ball (n:=d) x a).sameTrace_iff hbU
    hh.1 (hv.mono (ball_subset_ball hR.le)) ht htv).mpr EventuallyEq.rfl
  have h₂ := ((dls_annulus_lipschitz x ha hR).sameTrace_iff hbA
    hw.1 (hv.mono sdiff_subset) hw' hav).mpr EventuallyEq.rfl
  let v' := dlsPaste U v h
  have h₃ : SameSobolevTrace A w v' := by
    refine h₂.trans (SameSobolevTrace.of_ae_eq ?_)
    filter_upwards [ae_restrict_mem A.isOpen.measurableSet] with y hy
    exact (dlsPaste_of_notMem (U:=U) (fun h => hy.2 (ball_subset_closedBall h)) v _).symm
  let u := dlsPaste A v' w
  have hu : SameSobolevTrace V u v := (h₃.paste hA).trans (h₁.paste hU)
  obtain ⟨_,c,hc,rfl⟩ := hh
  obtain ⟨_,e,he,rfl⟩ := hw
  let p := fun j => dlsPaste A (dlsPaste U (b j) (c j)) (e j)
  have hp : IsLeastSobolevBound V 2 u p :=
    (hb'.paste_bounded hbU hU hc h₁).paste_bounded hbA hA he h₃
  have huv := hp.1.memMetric one_le_two
  refine ⟨u,⟨huv,p,hp,?_⟩,?_⟩
  · have hi : dlsEnergyOn p U = dlsEnergyOn c U := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
      have hy' : y ∉ A := fun h => h.2 (ball_subset_closedBall hy)
      simp only [p,dlsPaste_of_notMem hy',dlsPaste_of_mem hy]
    have ho : dlsEnergyOn p A = dlsEnergyOn e A := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem A.isOpen.measurableSet] with y hy
      simp only [p,dlsPaste_of_mem hy]
    exact (congrArg₂ (· + ·) hi ho).symm.trans (energy_split ha hR hp.1).symm
  · have hl := IsDLSLipschitzDomain.ball (n:=d) x R
    obtain ⟨t,ht',_⟩ := hl.trace_exists isBounded_ball huv
    exact ht'.congr_boundary ((hl.sameTrace_iff isBounded_ball huv hv ht' hout).mp hu)

end LeanGeometry.QValued
