module

public import LeanGeometry.GMT.QValued.DLSBlowup
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Translation symmetry of a tangent to a homogeneous map

DLS Lemma 3.24. The rescaled radial dilation by 1+sρ limits to
translation by sz. This works at every center z in the open ball.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {f g : Source m → Sym (Source n) Q}
  {x z : Source m} {ρ : ℕ → ℝ} {R α β : ℝ}
local notation "X" => Source m
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

/-- Continuity of dilation in both the factor and the unordered tuple. -/
theorem dls_tendsto_dilate {a : ℕ → ℝ} {v : ℕ → Z} {c : ℝ} {P : Z}
    (ha : Tendsto a atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 P)) :
    Tendsto (fun j => dilate (a j) (v j)) atTop (𝓝 (dilate c P)) := by
  have hc : Continuous (fun t => dilate t P) := by
    let F (b : Fin Q → Y) := forgetLabels (WithLp.toLp 2 b)
    have hf : Continuous F := forgetLabels_lipschitz.continuous.comp (PiLp.continuous_toLp 2 _)
    have he : (fun t => dilate t P) = F ∘ (fun t => fun i => t • sheets P i) := by
      funext t
      apply Subtype.ext
      symm
      change (List.ofFn (fun i => t • sheets P i) : Multiset Y) = Multiset.map (t • ·) P.val
      rw [← ofFn_sheets P,List.ofFn_comp',Multiset.map_coe]
    rw [he]
    apply hf.comp
    fun_prop
  have hh := hc.continuousAt.tendsto.comp ha
  rw [tendsto_iff_dist_tendsto_zero] at hv hh ⊢
  have hsum := (ha.abs.mul hv).add hh
  rw [mul_zero,zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => dist_nonneg) ?_
  intro j
  exact (dist_triangle _ (dilate (a j) P) _).trans
    (add_le_add (dls_matchingDist_dilate (a j) (v j) P).le le_rfl)

/-- Every locally uniform blow-up limit is constant in the direction of the center. -/
theorem dls_blowup_invariant (h : IsDLSHomogeneous f 0 R α) (hz : z ∈ ball (0:X) R)
    (hρ : Tendsto ρ atTop 𝓝₊) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f z (ρ j)) g atTop)
    (x : X) (s : ℝ) : g (x + s • z) = g x := by
  let a (j : ℕ) := 1 + s * ρ j
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa using (hρ.mono_right nhdsWithin_le_nhds).const_mul s |>.const_add 1
  have hp : Tendsto (fun j => a j ^ α) atTop (𝓝 1) := by
    simpa using ha.rpow_const (Or.inl one_ne_zero) (p:=α)
  have hx : Tendsto (fun j => a j • x + s • z) atTop (𝓝 (x + s • z)) := by
    simpa using (ha.smul_const x).add_const (s • z)
  have hy : Tendsto (fun j => z + ρ j • x) atTop (𝓝 z) := by
    simpa using ((hρ.mono_right nhdsWithin_le_nhds).smul_const x).const_add z
  have hy' : Tendsto (fun j => a j • (z + ρ j • x)) atTop (𝓝 z) := by
    simpa using ha.smul hy
  have h₁ := ht.tendsto_comp hg.continuousAt hx
  have h₂ := dls_tendsto_dilate hp (ht.tendsto_comp (hg.continuousAt (x:=x)) tendsto_const_nhds)
  rw [dilate_one] at h₂
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [ha.eventually (lt_mem_nhds one_pos),
    hy.eventually (isOpen_ball.mem_nhds hz), hy'.eventually (isOpen_ball.mem_nhds hz)] with j hj hy hy'
  have he : z + ρ j • (a j • x + s • z) = a j • (z + ρ j • x) := by
    unfold a
    module
  have hf : f (a j • (z + ρ j • x)) = dilate (a j ^ α) (f (z + ρ j • x)) := by
    simpa only [sub_zero,zero_add] using h _ hy (a j) hj (by simpa only [sub_zero,zero_add,mem_ball] using hy')
  simp only [dlsBlowup,he,hf,dilate_mul,mul_comm]

/-- Directions of translation invariance already present at the previous
stage persist through any locally uniform blow-up. -/
theorem dls_blowup_preserves_invariance
    (h : ∀ (y : X) (t : ℝ), f (y + t • x) = f y) (hg : Continuous g)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f z (ρ j)) g atTop)
    (y : X) (s : ℝ) : g (y + s • x) = g y := by
  refine tendsto_nhds_unique (ht.tendsto_comp (hg.continuousAt (x:=y+s • x)) tendsto_const_nhds)
    ((ht.tendsto_comp (hg.continuousAt (x:=y)) tendsto_const_nhds).congr' ?_)
  filter_upwards with j
  simp only [dlsBlowup,smul_add,smul_smul,← add_assoc,h]

end LeanGeometry.QValued
