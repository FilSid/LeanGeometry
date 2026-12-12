module

public import LeanGeometry.GMT.QValued.DLSLineAndHigher
import LeanGeometry.GMT.QValued.DLSBlowup
import LeanGeometry.GMT.QValued.DLSBoundaryTrace

/-! # A representative attaining the two boundary values in DLS Lemma 4.12

The Sobolev trace continues to hold after prescribing values on both
spheres. The construction uses the given representatives of the angular
data, so the boundary equalities are pointwise even for nonsmooth data.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace
attribute [local instance] matchingMetric

variable (d Q n : ℕ) [NeZero Q]
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q

/-- DLS Lemma 4.12 with Sobolev membership as the only hypothesis on
each datum, and both pointwise and Sobolev boundary values. -/
theorem dls_lemma_4_12_pointwise :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ f g : S → Z, MemSphereSobolev 2 f → MemSphereSobolev 2 g →
      ∃ (h : X → Z) (F G D : ℝ),
        HasSphereDirichletEnergy 1 f F ∧ HasSphereDirichletEnergy 1 g G ∧
        HasDirichletEnergy (dlsAnnulus (0:X) (1-ε) 1) h D ∧
        HasSobolevTrace (dlsAnnulus (0:X) (1-ε) 1) h (dlsAnnulusData (0:X) (1-ε) f g) ∧
        (∀ θ : S, h θ.val = g θ ∧ h ((1-ε) • θ.val) = f θ) ∧
        D ≤ C * (ε * F + ε * G + ε⁻¹ * ∫ θ : S, matchingDist (f θ) (g θ)^2 ∂σ) := by
  classical
  obtain ⟨C,hC,H⟩ := dls_lemma_4_12_all d Q n
  refine ⟨C,hC,fun ε he he' f g hf hg => ?_⟩
  obtain ⟨F,hF,_⟩ := hf.existsUnique_sphereEnergy 1
  obtain ⟨G,hG,_⟩ := hg.existsUnique_sphereEnergy 1
  obtain ⟨u,D,hD,ht,hle⟩ := H ε he he' f g F G hF hG
  let U := dlsAnnulus (0:X) (1-ε) 1
  let b := dlsAnnulusData (0:X) (1-ε) f g
  let h := (U : Set X).piecewise u b
  have hh : u =ᵐ[volume.restrict (U : Set X)] h := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
    exact (piecewise_eq_of_mem _ _ _ hy).symm
  refine ⟨h,F,G,D,hF,hG,hD.congr_ae hh,⟨ht.1,ht.2.1,fun T => ?_⟩,?_,hle⟩
  · exact (ht.2.2 T).congr (hh.fun_comp (fun z => matchingDist z T)) EventuallyEq.rfl
  intro θ
  have ha := sub_pos.mpr he'
  have hs := sub_lt_self (1:ℝ) he
  have direction (r : ℝ) (hr : 0 < r) : dlsDirection (0:X) (r • θ.val) = θ :=
    by simpa only [zero_add] using dls_direction_polar (0:X) hr θ
  have hn : θ.val ∉ (U : Set X) := fun hz =>
    (mem_ball.mp hz.1).ne (mem_sphere.mp θ.property)
  have hr : dist ((1-ε) • θ.val) 0 = 1-ε := by
    simpa only [zero_add] using dls_dist_polar (0:X) ha.le θ
  have hn' : (1-ε) • θ.val ∉ (U : Set X) := fun hz =>
    hz.2 (mem_closedBall.mpr hr.le)
  have hu := direction 1 one_pos
  rw [one_smul] at hu
  unfold h b
  rw [piecewise_eq_of_notMem _ _ _ hn,piecewise_eq_of_notMem _ _ _ hn']
  simp only [dlsAnnulusData,mem_sphere.mp θ.property,hr,hu,direction _ ha,
    ite_eq_right hs.ne',ite_true,and_self]

end LeanGeometry.QValued
