module

public import LeanGeometry.GMT.QValued.DLSFillingScale
public import LeanGeometry.GMT.QValued.DLSPinchEnergy
import LeanGeometry.GMT.QValued.DLSAngularSplit
import LeanGeometry.GMT.QValued.DLSAnnulusPaste
import LeanGeometry.GMT.QValued.DLSBoundedExtension

/-! # Tangential comparison with constants independent of the target dimension

A short splitting of configurations agrees with the identity on a neighborhood
of the reference configuration. Pinching the two maps only outside a smaller
neighborhood gives a uniform annular interpolation bound on this pair.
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

private theorem tail_cap {u : S → Z} (hu : MemSphereSobolev 2 u)
    (T : Z) {R r k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k)
    (hr : (2*(3+k)+2)*(2*R) ≤ r) :
    ∃ v : S → ℝ, MemLp v 2 σ ∧ (∀ θ, 0 ≤ v θ) ∧
      (∀ θ, r < (2*(3+k)+2) * dist (u θ) T → dist (u θ) T ≤ v θ) ∧
      (∀ θ, matchingDist (u θ) T ≤ R → v θ = 0) ∧
      (∀ θ, |v θ| ≤ 2 * matchingDist (u θ) T) := by
  obtain ⟨_,hb⟩ := hu.2.2
  let v (θ : S) := max (2 * (dist (u θ) T - R)) 0
  have hv : MemLp v 2 σ := (((hb.2 T).1.sub (memLp_const R)).const_mul 2).pos_part
  refine ⟨v,hv,fun _ => le_max_right ..,fun θ h => ?_,fun θ h => ?_,fun θ => ?_⟩
  · have ha : 2*R < dist (u θ) T :=
      lt_of_mul_lt_mul_left (hr.trans_lt h) (by positivity)
    exact le_max_of_le_left (by linarith)
  · change dist (u θ) T ≤ R at h
    exact max_eq_right (by linarith)
  · rw [abs_of_nonneg (show 0 ≤ v θ from le_max_right ..)]
    change max _ _ ≤ 2 * dist (u θ) T
    exact max_le (by linarith) (by positivity)

private theorem collapsed_bound [NeZero Q] (T : Z) {c : ℝ} (hc : 0 < c) :
    ∃ P, dist T (Sym.replicate Q P) ≤
      (2 * Q / c) * (c * Metric.diam {x | x ∈ T} / 2) := by
  obtain ⟨P,hP⟩ := dls_near_collapsed T
  refine ⟨P,?_⟩
  have hQ : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  have h : (Q:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
  rw [show 2 * Q / c * (c * Metric.diam {x | x ∈ T} / 2) =
    Q * Metric.diam {x | x ∈ T} by field_simp]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) diam_nonneg)
  rw [mul_pow]
  exact hP.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem dls_angular_step_uniform (hd : 3 ≤ d+1) (Q : ℕ) [NeZero Q]
    {C : ℝ} (hC : 0 < C) (hgap : C < 1 / (((d+1:ℕ):ℝ)-2))
    (ih : ∀ k, 0 < k → k < Q → ∀ (n : ℕ) [NeZero n], DLSFillingBound d n k C) :
    ∃ M A : ℝ, 0 ≤ M ∧ 0 < A ∧ A < 1 / (((d+1:ℕ):ℝ)-2) ∧
      ∀ (n : ℕ) [NeZero n] (u : S → Sym (Source n) Q) (G : ℝ),
      HasSphereDirichletEnergy 1 u G →
      (∃ P, (∫ θ : S, matchingDist (u θ) (Sym.replicate Q P)^2 ∂σ) ≤ M*G) ∨
      ∃ (h : X → Sym (Source n) Q) (D : ℝ), HasDirichletEnergy (ball 0 1) h D ∧
        HasSobolevTrace B h (u ∘ dlsDirection 0) ∧ D ≤ A*G := by
  let c := dlsDecompositionConstant Q
  have hc : 0 < c := dlsDecompositionConstant_pos Q
  let k : ℝ := 2 * Q / c
  have hk : 0 ≤ k := by unfold k; positivity
  let L := dlsPinchCost d k
  have hL : 0 < L := by unfold L dlsPinchCost; positivity
  let a := 1 / (((d+1:ℕ):ℝ)-2)
  have hg : 0 < a-C := sub_pos.mpr hgap
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2) (div_pos hg hL))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hε'
  have he : L*ε < a-C := by rw [mul_comm]; exact (lt_div_iff₀ hL).mp he₂
  have he' : ε < 1 := by linarith
  obtain ⟨P,N,hP,hN,h⟩ := dls_angular_tails_uniform hd Q (show 0 < ε^2 by positivity)
  let M := 4*(2*(3+k)+2)*N/c
  refine ⟨2*P + 2*(σ).real univ * Q * M^2,C+L*ε,by positivity,by positivity,?_,
    fun n _ u G hu => ?_⟩
  · change C+L*ε < a
    linarith
  rcases (hu.nonneg zero_le_one).eq_or_lt with hz|hG
  · right
    refine ⟨_,_,hu.radial_exact hd 0,hu.1.trace_unit_radial hd,?_⟩
    rw [← hz,mul_zero,mul_zero]
  obtain ⟨T,hT,ht⟩ := h n u G hG hu
  by_cases hD : Metric.diam {x | x ∈ T} ≤ M * Real.sqrt G
  · exact Or.inl (dls_center_estimate hu.1 T hT hG hD)
  right
  have hd' := lt_of_not_ge hD
  have hpos : 0 < Metric.diam {x | x ∈ T} := lt_trans (by unfold M; positivity) hd'
  let r := c * Metric.diam {x | x ∈ T} / 2
  have hr : 0 < r := by unfold r; positivity
  have hr' : (2*(3+k)+2)*(2*(N*Real.sqrt G)) ≤ r := by
    unfold M at hd'
    rw [div_mul_eq_mul_div] at hd'
    unfold r
    linarith only [(div_lt_iff₀ hc).mp hd']
  obtain ⟨v,hv,hn,hfar,hz,hv'⟩ := tail_cap hu.1 T (by positivity) hk hr'
  obtain ⟨p,hp⟩ := collapsed_bound T hc
  obtain ⟨K,J,hK,hJ,heq,g,l,_,_,_,heq',hs⟩ :=
    dls_decomposition_maps T (dls_diameter_finite T hpos)
  let F := fun A => dlsJoin heq (g A) (l A)
  have hfix (A) (ha : dist A T ≤ 2*r) : F A = A := by
    apply Subtype.ext
    apply heq'
    exact ha.trans_eq (by unfold r c; ring)
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.mk_one
    intro A B'
    apply le_of_sq_le_sq _ dist_nonneg
    exact (matchingDist_sq_le_add (dlsJoin_val heq (g A) (l A)).symm
      (dlsJoin_val heq (g B') (l B')).symm).trans (hs A B')
  obtain ⟨_,_,hg',hl,hle⟩ := hu.short_pair hd hs
  obtain ⟨w,D,hw,htw,hD'⟩ := dls_lower_pair_filling (ih K hK (by omega) n)
    (ih J hJ (by omega) n) hg' hl heq hC.le hle hd (sub_pos.mpr he') (sub_le_self _ hε.le)
  obtain ⟨_,hY,_⟩ := hg'.join_le hd hl heq
  obtain ⟨_,_,hw',htw',hW⟩ := dls_pinch_energy hd hr hk ⟨hε,he'⟩ he₁.le hp hF hfix
    hu hv hn hfar (ht v hv hz hv')
  obtain ⟨z,hz',htz⟩ := dls_annulus_paste hd (sub_pos.mpr he') (sub_lt_self _ hε)
    hY.1 hu.1 hw htw hw' htw'
  refine ⟨z,_,hz',htz,?_⟩
  rw [add_mul]
  exact add_le_add hD' hW

end LeanGeometry.QValued
