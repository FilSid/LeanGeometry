module

public import LeanGeometry.GMT.QValued.DLSFillingInduction
public import LeanGeometry.GMT.QValued.DLSEnergyDecayRegularity
import LeanGeometry.GMT.QValued.DLSSmallFilling
import LeanGeometry.GMT.QValued.DLSJoinTrace

/-! # Strict high-dimensional tangential comparison

DLS Proposition 3.10 for every fixed finite-dimensional target. The
coefficient is uniform in the radius, center, trace and minimizer.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology
attribute [local instance] matchingMetric

variable {d n Q : ℕ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "B" => (Opens.mk (ball (0:X) 1) isOpen_ball)

private theorem strict_fillings (hd : 3 ≤ d+1) (n : ℕ) [NeZero n] (Q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ k, 0 < k → k ≤ Q → DLSFillingBound d n k C := by
  induction Q with
  | zero =>
    have hd' : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast hd
    obtain ⟨C,hC,hC'⟩ := exists_between (show 0 < 1 / (((d+1:ℕ):ℝ)-2) by positivity)
    exact ⟨C,hC,hC',fun k hk hk' => by omega⟩
  | succ Q ih =>
    obtain ⟨C,hC,hC',ih⟩ := ih
    obtain ⟨M,A,hM,hA,hA',ha⟩ := dls_angular_step hd (Q+1) n hC hC'
      (fun k hk hk' => ih k hk (by omega))
    obtain ⟨L,hL,hL',hl⟩ := dls_small_filling hd (Q+1) n M hM
    refine ⟨max C (max A L),hC.trans_le (le_max_left ..),
      max_lt hC' (max_lt hA' hL'),fun k hk hk' => ?_⟩
    rcases lt_or_eq_of_le hk' with h|rfl
    · exact (ih k hk (by omega)).mono (le_max_left ..)
    intro u G hu
    rcases ha u G hu with ⟨P,hP⟩|⟨v,D,hv,ht,hD⟩
    · obtain ⟨v,D,hv,ht,hD⟩ := hl u G hu P hP
      exact ⟨v,D,hv,ht,hD.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (hu.nonneg zero_le_one))⟩
    · exact ⟨v,D,hv,ht,hD.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (hu.nonneg zero_le_one))⟩

theorem dls_strict_filling (hd : 3 ≤ d+1) (Q n : ℕ) [NeZero n] [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧ DLSFillingBound d n Q C := by
  obtain ⟨C,hC,hC',h⟩ := strict_fillings hd n Q
  exact ⟨C,hC,hC',h Q (NeZero.pos _) le_rfl⟩

variable {C r D G : ℝ} {f a : Source (d+1) → Sym (Source n) Q} {x : Source (d+1)}

theorem DLSFillingBound.comparison (hc : DLSFillingBound d n Q C) (hr : 0 < r)
    (hf : IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f)
    (he : HasDirichletEnergy (ball x r) f D)
    (ht : HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f a)
    (hg : HasSphereDirichletEnergy r (dlsSphereSlice x r a) G) :
    D ≤ C*r*G := by
  obtain ⟨H,hH,_⟩ := hg.1.existsUnique_sphereEnergy 1
  obtain ⟨v,E,hv,hv',hE⟩ := hc.scale hH x hr
  have ha : dlsSphereSlice x r a ∘ dlsDirection x =ᵐ[dlsBoundaryMeasure ⟨ball x r,isOpen_ball⟩] a := by
    apply dls_ae_boundary_of_spheres x hr
    filter_upwards with θ
    rw [Function.comp_apply,dls_direction_polar _ hr]
    rfl
  refine (((IsDLSLipschitzDomain.ball (n:=d) x r).minimizing_iff isBounded_ball he ht).mp
    hf _ _ _ hv hv' ha).trans (hE.trans_eq ?_)
  rw [hg.unique (hH.from_unit r),Nat.add_sub_cancel,pow_succ,inv_pow,div_eq_mul_inv]
  ring

theorem DLSFillingBound.tangential (hc : DLSFillingBound d n Q C) (hC : 0 ≤ C)
    {U : Opens X} (hf : IsDirMinimizing U f) : DLSTangentialComparison U f C := by
  intro y R _ hx b L hd
  have hv := hf.sobolev.mono hx
  filter_upwards [dls_sphere_slicing hv hd,dls_ae_ball_trace hv,
    ae_restrict_mem measurableSet_Ioo] with t ht htr hr
  obtain ⟨E,hE,h⟩ := ht
  have hm := hf.mono_bounded (U := ⟨ball y t,isOpen_ball⟩) isBounded_ball
    ((ball_subset_ball hr.2.le).trans hx)
  exact (hc.comparison hr.1 hm hm.sobolev.hasBallEnergy htr hE).trans
    (mul_le_mul_of_nonneg_left h (mul_nonneg hC hr.1.le))

/-- Proposition 3.10, high-dimensional case with a uniform strict improvement
for every fixed m, n and Q. -/
theorem dls_proposition_3_10_high (hd : 3 ≤ d+1) (Q n : ℕ) [NeZero n] [NeZero Q] :
    ∃ C : ℝ, 0 < C ∧ C < 1 / (((d+1:ℕ):ℝ)-2) ∧
    ∀ (x : X) (r : ℝ), 0 < r → ∀ (f a : X → Sym (Source n) Q) (D G : ℝ),
      IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f → HasDirichletEnergy (ball x r) f D →
      HasSobolevTrace ⟨ball x r,isOpen_ball⟩ f a →
      HasSphereDirichletEnergy r (dlsSphereSlice x r a) G → D ≤ C*r*G := by
  obtain ⟨C,hC,hC',hc⟩ := dls_strict_filling hd Q n
  exact ⟨C,hC,hC',fun _ _ hr _ _ _ _ => hc.comparison hr⟩

end LeanGeometry.QValued
