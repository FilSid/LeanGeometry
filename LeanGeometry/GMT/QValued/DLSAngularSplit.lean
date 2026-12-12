module

public import LeanGeometry.GMT.QValued.DLSAngularTails
public import LeanGeometry.GMT.QValued.DLSJoin
public import LeanGeometry.GMT.QValued.DLSBallSplitting
import LeanGeometry.GMT.QValued.DLSBoundedExtension
import LeanGeometry.GMT.QValued.DLSBlendIntegral

/-! # The two alternatives for a spherical datum in DLS §3.3.3

Either the distance to a collapsed configuration is controlled, or there
is a pair of lower-multiplicity data with no loss of total energy and
arbitrarily small L² error in their unordered union.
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

theorem dls_near_collapsed [NeZero Q] (T : Z) :
    ∃ P, matchingDist T (Sym.replicate Q P)^2 ≤ Q * (Metric.diam {x | x ∈ T})^2 := by
  classical
  let P := sheets T 0
  have hp : P ∈ T := (sheets_range T _).mpr ⟨0,rfl⟩
  have hb : IsBounded {x | x ∈ T} :=
    T.val.toFinset.finite_toSet.isBounded.subset (fun _ hx => Multiset.mem_toFinset.mpr hx)
  let a := WithLp.toLp 2 (sheets T)
  have he : forgetLabels a = T := Subtype.ext (ofFn_sheets _)
  refine ⟨P,?_⟩
  rw [← he,matchingDist_forgetLabels_replicate,he,PiLp.dist_eq_of_L2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin Q, (Metric.diam {x | x ∈ T})^2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg
        (dist_le_diam_of_mem hb ((sheets_range T _).mpr ⟨i,rfl⟩) hp) 2
    _ = _ := by simp

theorem dls_diameter_finite (T : Z) (h : 0 < Metric.diam {x | x ∈ T}) :
    dlsSeparation T < ⊤ := by
  rw [dlsSeparation_lt_top_iff]
  by_contra! h'
  exact h.not_ge (diam_le_of_forall_dist_le le_rfl (fun x hx y hy =>
    le_of_eq (dist_eq_zero.mpr (h' x hx y hy))))

theorem dls_center_estimate [NeZero Q] {u : S → Z} (hu : MemSphereSobolev 2 u)
    (T : Z) {P M G : ℝ} (hp : (∫ θ : S, matchingDist (u θ) T^2 ∂σ) ≤ P * G)
    (hG : 0 < G) (hD : Metric.diam {x | x ∈ T} ≤ M * Real.sqrt G) :
    ∃ A, (∫ θ : S, matchingDist (u θ) (Sym.replicate Q A)^2 ∂σ) ≤
      (2*P + 2*(σ).real univ * Q * M^2)*G := by
  obtain ⟨A,hA⟩ := dls_near_collapsed T
  let F := Sym.replicate Q A
  have hF : matchingDist T F ^ 2 ≤ Q * (M ^ 2 * G) := by
    rw [← Real.sq_sqrt hG.le,← mul_pow]
    exact hA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ diam_nonneg hD 2) (by positivity))
  obtain ⟨b,hb⟩ := hu.2.2
  refine ⟨A,?_⟩
  calc
    _ ≤ ∫ θ : S, (2 * matchingDist (u θ) T^2 + 2 * matchingDist T F^2) ∂σ := by
      apply integral_mono (hb.2 F).1.integrable_sq
        ((((hb.2 T).1.integrable_sq).const_mul _).add (integrable_const _))
      intro θ
      have h := pow_le_pow_left₀ (show 0 ≤ matchingDist (u θ) F from
        dist_nonneg (x := u θ) (y := F)) (matchingDist_triangle _ T _) 2
      change matchingDist (u θ) F ^ 2 ≤ 2 * matchingDist (u θ) T ^ 2 + 2 * matchingDist T F ^ 2
      nlinarith only [h,sq_nonneg (matchingDist (u θ) T - matchingDist T F)]
    _ ≤ _ := by
      rw [integral_add ((hb.2 T).1.integrable_sq.const_mul _) (integrable_const _),
        integral_const_mul,integral_const,smul_eq_mul]
      linarith only [hp,mul_le_mul_of_nonneg_left hF (show 0 ≤ (σ).real univ by positivity)]

theorem HasSphereDirichletEnergy.join_le {K J : ℕ} {u : S → Sym (Source n) K}
    {v : S → Sym (Source n) J} {F G : ℝ} (hd : 3 ≤ d+1)
    (hu : HasSphereDirichletEnergy 1 u F) (hv : HasSphereDirichletEnergy 1 v G)
    (hc : K + J = Q) :
    ∃ D, HasSphereDirichletEnergy 1 (fun θ => dlsJoin hc (u θ) (v θ)) D ∧ D ≤ F+G := by
  obtain ⟨E,hE,h⟩ := (hu.radial_exact hd 0).join_le (Ω := B) (hv.radial_exact hd 0)
    isBounded_ball hc
  let w := fun θ => dlsJoin hc (u θ) (v θ)
  change HasDirichletEnergy (ball (0:X) 1) (w ∘ dlsDirection 0) E at hE
  obtain ⟨D,hD,_⟩ := (hE.sphere_of_radial one_pos).existsUnique_sphereEnergy 1
  have hm : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast (show 2 < d+1 by omega)
  refine ⟨D,hD,le_of_mul_le_mul_left ?_ (show 0 < 1 / (((d+1:ℕ):ℝ)-2) by positivity)⟩
  rw [mul_add]
  exact (hE.radial_lower hd hD).trans h

/-- In the large-diameter alternative a short factorization loses at most
δ times the energy in squared L² distance. The threshold is uniform in u. -/
theorem dls_angular_split (hd : 3 ≤ d+1) (Q n : ℕ) [NeZero Q] [NeZero n]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : S → Sym (Source n) Q) (G : ℝ),
      0 < G → HasSphereDirichletEnergy 1 u G →
      (∃ A, (∫ θ : S, matchingDist (u θ) (Sym.replicate Q A)^2 ∂σ) ≤ M*G) ∨
      ∃ K J : ℕ, 0 < K ∧ 0 < J ∧ ∃ (hc : K+J=Q)
        (v : S → Sym (Source n) K) (w : S → Sym (Source n) J) (F H : ℝ),
        HasSphereDirichletEnergy 1 v F ∧ HasSphereDirichletEnergy 1 w H ∧ F+H ≤ G ∧
        (∫ θ : S, matchingDist (dlsJoin hc (v θ) (w θ)) (u θ)^2 ∂σ) ≤ δ*G := by
  obtain ⟨P,N,hP,hN,h⟩ := dls_angular_tails hd Q n hδ
  let k := dlsDecompositionConstant Q
  have hk : 0 < k := dlsDecompositionConstant_pos Q
  refine ⟨2*P + 2*(σ).real univ * Q * (N/k)^2,by positivity,fun u G hG hu => ?_⟩
  obtain ⟨T,hT,ht⟩ := h u G hG hu
  by_cases hD : Metric.diam {x | x ∈ T} ≤ (N/k) * Real.sqrt G
  · exact Or.inl (dls_center_estimate hu.1 T hT hG hD)
  right
  have hd' := lt_of_not_ge hD
  have hpos : 0 < Metric.diam {x | x ∈ T} := lt_trans (by positivity) hd'
  obtain ⟨K,J,hK,hJ,hc,g,l,_,_,_,he,hs⟩ :=
    dls_decomposition_maps T (dls_diameter_finite T hpos)
  obtain ⟨F,H,hF,hH,hle⟩ := hu.short_pair hd hs
  refine ⟨K,J,hK,hJ,hc,_,_,F,H,hF,hH,hle,?_⟩
  let W := fun θ => dlsJoin hc (g (u θ)) (l (u θ))
  have heq (A) (ha : matchingDist A T ≤ N * Real.sqrt G) : dlsJoin hc (g A) (l A) = A := by
    apply Subtype.ext
    apply he
    rw [div_mul_eq_mul_div] at hd'
    exact ha.trans (((div_lt_iff₀ hk).mp hd').le.trans_eq (mul_comm _ _))
  have ht' := heq T (by rw [matchingDist_self]; positivity)
  obtain ⟨_,hw,_⟩ := hF.join_le hd hH hc
  apply ht _ (hw.1.memLp_dist hu.1)
  · intro θ hθ
    change matchingDist (dlsJoin hc (g (u θ)) (l (u θ))) (u θ) = 0
    rw [heq (u θ) hθ,matchingDist_self]
  intro θ
  have hshort : matchingDist (W θ) T ≤ matchingDist (u θ) T := by
    apply le_of_sq_le_sq _ (show 0 ≤ matchingDist (u θ) T from dist_nonneg (x:=u θ) (y:=T))
    exact (matchingDist_sq_le_add (dlsJoin_val hc (g (u θ)) (l (u θ))).symm
      ((dlsJoin_val hc (g T) (l T)).symm.trans (congrArg Subtype.val ht'))).trans (hs _ _)
  change |matchingDist (W θ) (u θ)| ≤ _
  rw [abs_of_nonneg (show 0 ≤ matchingDist (W θ) (u θ) from
    dist_nonneg (x:=W θ) (y:=u θ)),two_mul]
  exact (matchingDist_triangle _ T _).trans (add_le_add hshort (matchingDist_comm _ _).le)

end LeanGeometry.QValued
