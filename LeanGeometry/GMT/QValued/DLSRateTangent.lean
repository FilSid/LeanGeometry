module

public import LeanGeometry.GMT.QValued.DLSRateLimit
public import LeanGeometry.GMT.QValued.DLSBlowup
import LeanGeometry.GMT.QValued.DLSWhiteEmbedding
import LeanGeometry.GMT.QValued.DLSCylindricalTangent
import LeanGeometry.GMT.QValued.DLSNonvanishing

/-! # Uniqueness of the planar tangent map

DLS Theorem 5.3. The distributional argument gives uniqueness on the unit
disk. Homogeneity then gives uniqueness everywhere. Compactness upgrades
the subsequential conclusion of Theorem 3.19 to full convergence.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : X} {f g : X → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x

variable [NeZero n] [NeZero Q] {k : X → Sym (Source n) Q} {ρ τ : ℕ → ℝ}

/-- Uniqueness for any two sequences of positive scales tending to zero. -/
theorem HasDLSBlowupLimit.planar_unique (h : HasDLSBlowupLimit f x α)
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R)) (hR : 0 < R)
    (hD : ∀ r ∈ Ioo 0 R, 0 < D r) (ha : 0 < α)
    (hρ : Tendsto ρ atTop 𝓝₊)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ j)) g atTop)
    (hτ : Tendsto τ atTop 𝓝₊)
    (ht' : TendstoLocallyUniformly (fun j => dlsBlowup f x (τ j)) k atTop) :
    g = k := by
  have hg := h.tangent hρ ht
  have hk := h.tangent hτ ht'
  obtain ⟨γ,hγ,C,hC,H₀,hH,hb⟩ := dls_rate_of_limit hm hc hR hD ha h.1
  obtain ⟨N,_,_,ξ,hi,hξ,_,_,hcone⟩ := white_bilipschitz_embedding_conic Q n
  have he (z : X) (hz : z ∈ 𝔹) : g z = k z := by
    apply hi
    ext i
    let φ (P : Sym (Source n) Q) := ξ P i
    have hl : LipschitzWith 1 φ := by
      apply LipschitzWith.of_dist_le_mul
      intro P Z
      apply le_trans _ (hξ.dist_le_mul P Z)
      rw [dist_eq_norm,dist_eq_norm]
      exact PiLp.norm_apply_le (ξ P - ξ Z) i
    have hd (s : ℝ) (hs : 0 ≤ s) (P) : φ (dilate s P) = s * φ P := by
      unfold φ
      rw [hcone s hs]
      rfl
    exact dls_rate_coordinate_unique hm hc hR hD ha hγ hC hH hb hl hd
      hρ hg.continuous ht hτ hk.continuous ht' hz
  funext y
  let r := (1+‖y‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hy : r • y ∈ 𝔹 := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < 1+‖y‖)).mpr (by linarith)
  have hu := hg.homogeneous (r • y) r⁻¹ (inv_pos.mpr hr)
  rw [he _ hy,← hk.homogeneous _ _ (inv_pos.mpr hr),inv_smul_smul₀ hr.ne'] at hu
  exact hu

/-- DLS Theorem 5.3. The convergence holds locally uniformly in the plane
as the scale tends to zero through all positive radii. -/
theorem dls_theorem_5_3 (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0) (hD : ∀ r ∈ Ioo 0 R, 0 < D r) :
    ∃ (α : ℝ) (g : X → Sym (Source n) Q), 0 < α ∧ IsDLSTangent g α ∧
      TendstoLocallyUniformly (dlsBlowup f x) g 𝓝₊ := by
  obtain ⟨α,ha,_,h⟩ := dls_theorem_3_19_planar hmin hc hR hz hD
  obtain ⟨ρ,_,_,hρ⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨d,g,hd,ht,hg⟩ := h.2 ρ hρ
  refine ⟨α,g,ha,hg,tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_⟩
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hn
  obtain ⟨τ,hτ,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨e,k,he,ht',_⟩ := h.2 τ hτ
  have hkg := h.planar_unique hmin hc hR hD ha
    (hρ.comp hd.tendsto_atTop) ht (hτ.comp he.tendsto_atTop) ht'
  rw [← hkg] at ht'
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp ht' K hK
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  exact hbad (e j) hj

/-- It suffices to assume positive energy on the original disk. -/
theorem dls_theorem_5_3_of_energy (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0) (hD : 0 < D R) :
    ∃ (α : ℝ) (g : X → Sym (Source n) Q), 0 < α ∧ IsDLSTangent g α ∧
      TendstoLocallyUniformly (dlsBlowup f x) g 𝓝₊ := by
  have hn := hmin.sobolev.hasBallEnergy.exists_nonzero (Ω:=V) isBounded_ball hD
  exact dls_theorem_5_3 hmin hc hR hz fun _ hr =>
    dls_ball_energy_pos isBounded_ball hmin hc (Subset.refl _) hz hn hr

end LeanGeometry.QValued
