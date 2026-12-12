module

public import LeanGeometry.GMT.QValued.DLSRadialExact
public import LeanGeometry.GMT.QValued.DLSAnnulus
import LeanGeometry.GMT.QValued.DLSRadialLebesgue
import LeanGeometry.GMT.QValued.DLSScalarCalculus
import LeanGeometry.GMT.QValued.DLSJoin
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # The zero-dimensional unit sphere and radial lifts on the line

Both angular points are isolated. Radial lifts are locally constant
off the center and have zero energy on any annular interval.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology Topology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {n Q : ℕ} {a R ε F G : ℝ}
local notation "X" => Source 1
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "Z" => Sym (Source n) Q
local notation "o" => Sym.replicate Q (0 : Source n)
variable {x y : X} {f g : S → Z} {Ω : Opens X}
local notation "𝒜" => dlsAnnulus x a R
local notation "𝔹" => ball (0:X) 1

private theorem dir_coord (θ : S) : |θ.val 0| = 1 := by
  have h := norm_eq_of_mem_sphere θ
  rw [EuclideanSpace.norm_eq] at h
  rwa [Fin.sum_univ_one,Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs] at h

private theorem dir_eq_or_opp (u v : S) : u = v ∨ u.val = -v.val := by
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp (show (u.val 0)^2 = (v.val 0)^2 by
    rw [← sq_abs (u.val 0),← sq_abs (v.val 0),dir_coord u,dir_coord v])
  rcases h with h|h
  · left
    apply Subtype.ext
    ext i
    exact Subsingleton.elim i 0 ▸ h
  right
  ext i
  rw [Subsingleton.elim i 0]
  exact h

theorem dls_line_sphere_finite : Finite S := by
  let e := dlsDirection (0:X) 0
  let v : S := ⟨-e.val,by rw [mem_sphere_zero_iff_norm,norm_neg,norm_eq_of_mem_sphere]⟩
  have h : ∀ u : S, u = e ∨ u = v := by
    intro u
    exact (dir_eq_or_opp u e).imp_right fun h => Subtype.ext h
  have h' : (univ : Set S) ⊆ {e,v} := fun u _ => by simpa using h u
  exact Set.finite_univ_iff.mp ((Set.finite_singleton _).insert _ |>.subset h')

/-- Every pair of endpoint configurations is Sobolev, with zero
tangential derivative on the zero-dimensional unit sphere. -/
theorem dls_line_sphere_energy (R : ℝ) (f : S → Z) : HasSphereDirichletEnergy R f 0 := by
  let : Finite S := dls_line_sphere_finite
  have h : IsSphereSobolevBound 2 f (fun _ _ => 0) := by
    refine ⟨fun _ => ⟨MemLp.zero,.of_forall fun _ => le_rfl⟩,fun T => ⟨?_,fun j => ?_⟩⟩
    · let u (θ : S) := matchingDist (f θ) T
      obtain ⟨C,hC⟩ := (Set.finite_range (fun θ => ‖u θ‖)).bddAbove
      exact MemLp.of_bound (measurable_of_finite u).aestronglyMeasurable C
        (.of_forall fun θ => hC (mem_range_self _))
    refine ⟨0,MemLp.zero,?_,.of_forall fun _ => by simp⟩
    intro ψ _
    have hv (θ : S) : dlsSphereVector j θ = 0 := by
      rw [Subsingleton.elim j 0]
      have he : θ.val 0 * θ.val 0 = 1 := by rw [← sq,← sq_abs,dir_coord,one_pow]
      ext i
      rw [Subsingleton.elim i 0]
      simp [dlsSphereVector,he]
    simp [hv]
  let : MeasurableSpace Z := borel _
  exact ⟨⟨one_le_two,(measurable_of_finite f).aemeasurable,_,h⟩,_,⟨h,fun _ hu j =>
    (hu.1 j).2⟩,by simp⟩

theorem dls_line_direction (x y z : X) :
    dlsDirection x y = dlsDirection x z ∨ dist y x + dist z x = dist y z := by
  rcases dir_eq_or_opp (dlsDirection x y) (dlsDirection x z) with h|h
  · exact .inl h
  right
  have he : y-z = (dist y x + dist z x) • (dlsDirection x y).val := by
    rw [add_smul]
    conv_rhs => rhs; rw [h,smul_neg]
    rw [eq_sub_iff_add_eq'.mpr (dls_center_add_direction x y),
      eq_sub_iff_add_eq'.mpr (dls_center_add_direction x z)]
    abel
  rw [dist_eq_norm y z,he,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_of_nonneg
    (by positivity)]

theorem dls_line_direction_local {z : X} (hz : z ∈ ball y (dist y x)) :
    dlsDirection x z = dlsDirection x y :=
  (dls_line_direction x z y).resolve_right (fun he =>
    (mem_ball.mp hz).not_ge (he ▸ le_add_of_nonneg_left dist_nonneg))


theorem dls_line_lift_energy (ha : 0 < a) (hR : a < R) (f : S → Z) :
    HasDirichletEnergy (𝒜 : Set X) (f ∘ dlsDirection x) 0 := by
  have hb : IsBounded (𝒜 : Set X) := isBounded_ball.subset sdiff_subset
  have hs : IsDLSShell x a R 𝒜 := IsDLSShell.annulus x ha.le hR
  obtain ⟨_,_,_,h⟩ := (dls_line_sphere_energy 1 f).1
  have hd : IsSobolevBound (𝒜 : Set X) 2 (f ∘ dlsDirection x) (fun _ _ => 0) := by
    refine ⟨fun _ => ⟨MemLp.zero,.of_forall fun _ => le_rfl⟩,fun T => ?_⟩
    let u (y : X) := matchingDist (f (dlsDirection x y)) T
    have he (y : X) (hy : y ∈ (𝒜 : Set X)) : 0 < dist y x :=
      ha.trans (lt_of_not_ge fun he => hy.2 (mem_closedBall.mpr he))
    have hu (y z : X) (hz : z ∈ ball y (dist y x)) : u z = u y :=
      congrArg (fun θ => matchingDist (f θ) T) (dls_line_direction_local hz)
    have hl : LocallyLipschitzOn (𝒜 : Set X) u := by
      intro y hy
      refine ⟨0,ball y (dist y x),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y (he y hy)),?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      rw [hu _ _ hz,hu _ _ hw,dist_self]
      positivity
    refine ⟨hs.memLp_lift (h.2 T).1,fun j =>
      ⟨0,MemLp.zero,?_,.of_forall fun _ => by simp⟩⟩
    apply dls_partial_of_line (Ω := 𝒜)
    apply hl.hasWeakLineDerivOn
    filter_upwards with y hy
    have hh : u =ᶠ[𝓝 y] fun _ => u y := by
      filter_upwards [ball_mem_nhds y (he y hy)] with z hz using hu y z hz
    exact ((hasFDerivAt_const (u y) y (𝕜 := ℝ)).congr_of_eventuallyEq hh).hasLineDerivAt _
  obtain ⟨D,hD,_⟩ := (hd.memMetric one_le_two).existsUnique_dirichletEnergy (𝒜).isOpen hb
  have hz : D = 0 := le_antisymm (by simpa using hD.le_bound_integral hd) hD.nonneg
  rwa [← hz]

theorem dls_line_integral {U : Set X} (h : IsDLSShell x a R U) {w : S → ℝ}
    (hw : IntegrableOn (w ∘ dlsDirection x) U) :
    (∫ y in U, w (dlsDirection x y)) = (R-a) * ∫ θ : S, w θ ∂σ := by
  change (∫ y in U, (w ∘ dlsDirection x) y) = _
  rw [h.integral_spheres hw]
  have he : (∫ _ in Ioo a R, ∫ θ : S, w θ ∂σ) = (R-a) * ∫ θ : S, w θ ∂σ := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr h.lt.le)]
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp only [Nat.sub_self,pow_zero,one_mul,Function.comp_apply,
    dls_direction_polar _ (h.nonneg.trans_lt ht.1)]

end LeanGeometry.QValued
