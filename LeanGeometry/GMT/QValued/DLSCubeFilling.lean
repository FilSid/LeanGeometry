module

public import LeanGeometry.GMT.QValued.DLSCubeTrace
public import LeanGeometry.GMT.QValued.DLSRadialCollar
import LeanGeometry.GMT.QValued.DLSVariationLocal

/-!
# De Lellis–Spadaro, erratum, Lemma E.2

In dimension m = d+1 ≥ 2, every Sobolev boundary map on a cube has an
extension with energy bounded by the side length times a fixed multiple
of the boundary energy. The extension is obtained intrinsically, with
the prescribed Sobolev trace and pointwise boundary values. There is no
upper bound on the side length.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
variable {x y : Source (d+1)}
attribute [local instance] matchingMetric

/-- The lower-corner parametrization of the cube of side ε, in terms
of its center and half side length. -/
theorem dlsClosedCube_lower_corner (a : X) (ε : ℝ) :
    dlsClosedCube (a + WithLp.toLp 2 (fun _ => ε/2)) (ε/2) =
      {y | ∀ i, y i ∈ Icc (a i) (a i + ε)} := by
  ext y
  simp only [dlsClosedCube,mem_ofPred_eq,PiLp.add_apply,
    abs_le,mem_Icc]
  exact forall_congr' fun _ => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Lemma E.2 for a cube with arbitrary center x and side length 2R.
The use of a homogeneous collar yields equality everywhere on the
boundary for the supplied representative, as well as the trace identity. -/
theorem dls_lemma_E_2 (Q n : ℕ) [NeZero Q] (hd : 2 ≤ d+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) {R : ℝ}, 0 < R →
      ∀ {φ : X → Sym (Source n) Q} {F : ℝ}, HasCubeBoundaryEnergy x R φ F →
      ∃ (g : X → Sym (Source n) Q) (D : ℝ),
        HasDirichletEnergy (dlsOpenCube x R) g D ∧
        HasSobolevTrace (dlsOpenCube x R) g φ ∧
        EqOn g φ (frontier (dlsClosedCube x R)) ∧ D ≤ C*(2*R)*F := by
  obtain ⟨C,hC,h⟩ := dls_intrinsic_radial_collar n Q hd
  refine ⟨C*(1+M^2)/2,by positivity,?_⟩
  intro z r hr φ F hF
  obtain ⟨G,hG,hle⟩ := hF.angular hd hr
  obtain ⟨g,D,hD,he,hb⟩ := h z hr hG
  let W := dlsOpenCube z r
  let U : Opens X := ⟨ball z (3*M*r),isOpen_ball⟩
  have hwu : W ≤ U := SetLike.coe_subset_coe.mp ((dlsOpenCube_subset_ball z r).trans
    (ball_subset_ball (by linarith [show 0 < M*r by positivity])))
  have hs := SetLike.coe_subset_coe.mpr hwu
  obtain ⟨hm,b,hb',hd'⟩ := hD
  have hg := hm.mono hs
  have hi : IntegrableOn (fun y => ∑ j, (b j y)^2) (U : Set X) :=
    integrable_finsetSum _ fun j _ => (hb'.1.1 j).1.integrable_sq
  refine ⟨g,_,⟨hg,b,hb'.mono (Ω:=U) isBounded_ball one_le_two hwu,rfl⟩,
    hF.1.radial_trace hr hg (fun y hy hy' =>
      he y hy'.le (mem_ball.mp (dlsOpenCube_subset_ball z r hy)).le),?_,?_⟩
  · intro y hy
    have hpol := dlsCubePolar_direction hr hy
    have hdist : dist y z = r/dlsCubeGauge (dlsDirection z y) :=
      congrArg (fun w => dist w z) hpol.symm |>.trans
        (dls_dist_polar z (div_nonneg hr.le (dlsCubeGauge_pos _).le) _)
    have hrad := dlsCubeGauge_radius hr (dlsDirection z y)
    exact (he y (by linarith [hrad.1]) (hdist.trans_le hrad.2)).trans (congrArg φ hpol)
  · refine (setIntegral_mono_set hi
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (.of_forall fun _ hy => hs hy)).trans ?_
    refine hd'.symm.trans_le ?_
    exact hb.trans ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C*r)).trans_eq (by ring))

end LeanGeometry.QValued
