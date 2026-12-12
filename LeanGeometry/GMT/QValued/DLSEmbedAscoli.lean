module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Topology.MetricSpace.Holder

/-! # Compactness below the optimal Hölder exponent

Uniform estimates in any proper metric target give a subsequence
converging uniformly and in every strictly weaker Hölder topology.
For a metric target, express convergence of the difference seminorm
after any Lipschitz embedding in a normed group. A single subsequence
works simultaneously for all such embeddings.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Filter Metric
open scoped NNReal Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : Set X}
    {f : ℕ → X → Y} {g : X → Y} {K α : ℝ}

/-- Interpolation of a uniform error with a common Hölder bound,
simultaneously for all 1-Lipschitz tests into any fixed normed group. -/
theorem dls_holder_interpolation (hK : 0 ≤ K)
    (hh : ∀ n, ∀ x ∈ s, ∀ y ∈ s, dist (f n x) (f n y) ≤ K * dist x y ^ α)
    (hlim : TendstoUniformlyOn f g atTop s) {β : ℝ} (hβ : 0 < β) (hlt : β < α)
    {ε : ℝ} (hε : 0 < ε) {Z : Type*} [NormedAddCommGroup Z] :
    ∀ᶠ n in atTop, ∀ (F : Y → Z), LipschitzWith 1 F → ∀ x ∈ s, ∀ y ∈ s,
      ‖(F (f n x) - F (g x)) - (F (f n y) - F (g y))‖ ≤ ε * dist x y ^ β := by
  have hg (x) (hx : x ∈ s) (y) (hy : y ∈ s) :
      dist (g x) (g y) ≤ K * dist x y ^ α :=
    le_of_tendsto ((hlim.tendsto_at hx).dist (hlim.tendsto_at hy))
      (Eventually.of_forall fun n => hh n x hx y hy)
  have hgap : 0 < α - β := sub_pos.mpr hlt
  have hmod : Tendsto (fun d : ℝ => 2*K*d^(α-β)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => 2*K*d^(α-β)) :=
      continuous_const.mul (Real.continuous_rpow_const hgap.le)
    have ht := hc.tendsto 0
    rw [Real.zero_rpow hgap.ne', mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδK⟩ := (hpos.and (hmod.eventually (Iio_mem_nhds hε))).exists
  change 0 < δ at hδ
  change 2*K*δ^(α-β) < ε at hδK
  have htol : 0 < ε * δ^β / 2 := half_pos (mul_pos hε (Real.rpow_pos_of_pos hδ _))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim _ htol] with n hn
  intro F hF x hx y hy
  have hd (x y : Y) : ‖F x - F y‖ ≤ dist x y := by
    rw [← dist_eq_norm]
    simpa using hF.dist_le_mul x y
  by_cases hxy : dist x y ≤ δ
  · have hs : 2*K*dist x y^(α-β) ≤ ε :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy hgap.le)
        (mul_nonneg (by norm_num) hK)).trans hδK.le
    rw [sub_sub_sub_comm]
    calc
      _ ≤ ‖F (f n x) - F (f n y)‖ + ‖F (g x) - F (g y)‖ := norm_sub_le _ _
      _ ≤ K * dist x y^α + K * dist x y^α :=
        add_le_add ((hd _ _).trans (hh n x hx y hy)) ((hd _ _).trans (hg x hx y hy))
      _ = (2*K*dist x y^(α-β)) * dist x y^β := by
        rw [mul_assoc (2*K), ← Real.rpow_add_of_nonneg dist_nonneg hgap.le hβ.le,
          sub_add_cancel]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg dist_nonneg _)
  · have hfar := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le (le_of_not_ge hxy) hβ.le) hε.le
    have ha := hn x hx
    have hb := hn y hy
    rw [dist_comm] at ha hb
    exact (norm_sub_le _ _).trans ((add_le_add (hd _ _) (hd _ _)).trans
      (by linarith only [ha,hb,hfar]))

/-- Uniform compactness of a uniformly bounded Hölder family on a
relatively compact domain. The maps need only be given on the domain. -/
theorem dls_holder_compact [ProperSpace Y] (P : Y) {M : ℝ}
    (hs : IsCompact (closure s)) (hK : 0 ≤ K) (hα : 0 < α)
    (hb : ∀ n, ∀ x ∈ s, dist (f n x) P ≤ M)
    (hh : ∀ n, ∀ x ∈ s, ∀ y ∈ s, dist (f n x) (f n y) ≤ K * dist x y ^ α) :
    ∃ (σ : ℕ → ℕ) (g : X → Y), StrictMono σ ∧ TendstoUniformlyOn (f ∘ σ) g atTop s ∧
      ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ K * dist x y ^ α := by
  classical
  let : CompactSpace (closure s) := isCompact_iff_compactSpace.mp hs
  let i := Set.inclusion (subset_closure : s ⊆ closure s)
  have hi : IsUniformInducing i := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  let F (n : ℕ) := (hi.isDenseInducing hd).extend (s.domRestrict (f n))
  have hu (n : ℕ) : UniformContinuous (s.domRestrict (f n)) := by
    have h : HolderOnWith ⟨K,hK⟩ ⟨α,hα.le⟩ (f n) s :=
      HolderOnWith.of_dist_le (hh n)
    exact uniformContinuousOn_iff_restrict.mp (h.uniformContinuousOn hα)
  have hc (n : ℕ) : Continuous (F n) :=
    (uniformContinuous_uniformly_extend hi hd (hu n)).continuous
  have he (n : ℕ) (x : s) : F n (i x) = f n x :=
    (hi.isDenseInducing hd).extend_eq (hu n).continuous x
  have hbd (n : ℕ) : ∀ x : closure s, dist (F n x) P ≤ M := by
    apply isClosed_property hd ((isClosed_le ((hc n).dist continuous_const) continuous_const))
    intro x
    rw [he]
    exact hb n x x.2
  have hhl (n : ℕ) : ∀ x y : closure s, dist (F n x) (F n y) ≤ K * dist x y ^ α := by
    refine isClosed_property2 (p := fun x y => dist (F n x) (F n y) ≤ K * dist x y ^ α) hd ?_ ?_
    · exact isClosed_le (((hc n).comp continuous_fst).dist ((hc n).comp continuous_snd))
        (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
          (continuous_fst.dist continuous_snd)))
    intro x y
    rw [he,he]
    exact hh n x x.2 y y.2
  let G (n : ℕ) : BoundedContinuousFunction (closure s) Y :=
    BoundedContinuousFunction.mkOfCompact ⟨F n,hc n⟩
  have hbd' (p : BoundedContinuousFunction (closure s) Y) (x : closure s) (hp : p ∈ range G) :
      p x ∈ closedBall P M := by
    obtain ⟨n,rfl⟩ := hp
    exact mem_closedBall.mpr (hbd n x)
  have heq : Equicontinuous ((↑) : range G → closure s → Y) := by
    intro x
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have hcont : Continuous (fun y : closure s => K * (dist x y)^α) :=
      continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
        (continuous_const.dist continuous_id))
    have hsmall := (hcont.tendsto x).eventually (Iio_mem_nhds (show
        K * (dist x x)^α < ε by simpa [Real.zero_rpow hα.ne'] using hε))
    filter_upwards [hsmall] with y hy
    rintro ⟨_,n,rfl⟩
    exact (hhl n x y).trans_lt hy
  have hcompact := BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall P M)
    (range G) hbd' heq
  obtain ⟨U,_,σ,hσ,hU⟩ := hcompact.tendsto_subseq
    (x := G) (fun n => subset_closure (mem_range_self n))
  let g (x : X) := if hx : x ∈ s then U (i ⟨x,hx⟩) else P
  have hlim : TendstoUniformlyOn (f ∘ σ) g atTop s := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hU) ε hε] with n hn
    intro x hx
    rw [show g x = U (i ⟨x,hx⟩) from dite_eq_left hx,Function.comp_apply,
      ← show F (σ n) (i ⟨x,hx⟩) = f (σ n) x from he (σ n) ⟨x,hx⟩]
    exact hn (i ⟨x,hx⟩)
  refine ⟨σ,g,hσ,hlim,fun x hx y hy => ?_⟩
  exact le_of_tendsto ((hlim.tendsto_at hx).dist (hlim.tendsto_at hy))
    (.of_forall fun n => hh (σ n) x hx y hy)

end LeanGeometry.QValued
