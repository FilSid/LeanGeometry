module

public import LeanGeometry.GMT.QValued.DLSRoll
public import LeanGeometry.GMT.QValued.DLSLipschitzTest
import LeanGeometry.GMT.QValued.DLSScalarLocality
import LeanGeometry.GMT.QValued.DLSPairGradient
import LeanGeometry.GMT.QValued.DLSDenseGradientLimit
import LeanGeometry.GMT.QValued.LipschitzSobolev
import LeanGeometry.GMT.QValued.HirschRetraction
import Mathlib.Topology.Compactness.Lindelof

/-! # Local metric domination on the punctured disk -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {n P Q : ℕ} {Ω : Opens (Source 2)} {f g : Source 2 → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source 2))

variable {x y : Source 2} {r R α : ℝ}
local notation "X" => Source 2
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)

local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1
local notation "μ" => volume.restrict 𝔹

variable {M : Type*} [MetricSpace M] [SeparableSpace M]
  {V : Source 2 → M} {u : Source 2 → ℝ} {b : Fin 2 → Source 2 → ℝ}


omit [SeparableSpace M] in
private theorem extend_bound {W : Set X} {K : ℝ≥0}
    (h : ∀ x ∈ W, ∀ y ∈ W, dist (u x) (u y) ≤ K * dist (V x) (V y)) :
    ∃ φ : M → ℝ, LipschitzWith K φ ∧ ∀ x ∈ W, u x = φ (V x) := by
  classical
  let F (v : M) := if hv : v ∈ V '' W then u hv.choose else 0
  have he (x : X) (hx : x ∈ W) : u x = F (V x) := by
    have ha := mem_image_of_mem V hx
    rw [show F (V x) = u ha.choose from dite_eq_left ha]
    have hl := h x hx _ ha.choose_spec.1
    rw [ha.choose_spec.2,dist_self,mul_zero] at hl
    exact dist_le_zero.mp hl
  have hl : LipschitzOnWith K F (V '' W) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [← he x hx,← he y hy]
    exact h x hx y hy
  obtain ⟨φ,hφ,hφ'⟩ := hl.extend_real
  exact ⟨φ,hφ,fun x hx => (he x hx).trans (hφ' (mem_image_of_mem _ hx))⟩

omit [SeparableSpace M] in
private theorem graph_estimate
    (hV : ∀ a, DLSScalarBound 𝒟 2 (fun z => dist (V z) a) b)
    (t : WithLp 2 (M × X)) :
    DLSScalarBound 𝒟 2 (fun z => dist (WithLp.toLp 2 (V z,z)) t)
      (fun j z => Real.sqrt ((b j z)^2 + 1^2)) := by
  have hi : IsSobolevBound 𝔹 2 (fun z => Sym.replicate 1 z) (fun _ _ => 1) := by
    exact (memMetricSobolev_of_lipschitz _ isOpen_ball isBounded_ball (K:=1)
      (fun x y => by rw [matchingDist_one_replicate,NNReal.coe_one,one_mul]) 2 one_le_two).2
  have h : DLSScalarBound 𝒟 2 (fun z => dist z t.snd) (fun _ _ => 1) := by
    simpa only [matchingDist_one_replicate] using! hi.2 (Sym.replicate 1 t.snd)
  obtain ⟨hu,hu'⟩ := hV t.fst
  choose G hG hd he using hu'
  choose H hH hd' he' using h.2
  have hw := dls_pair_gradient (Ω:=𝒟) one_le_two hu h.1 (fun j => ⟨hG j,hd j⟩)
    (fun j => ⟨hH j,hd' j⟩)
  have hw' := hw.dist isBounded_ball one_le_two 0
  simp only [dist_zero_right,dlsPair_norm] at hw'
  simp only [dls_product_dist]
  refine ⟨hw'.1,fun j => ?_⟩
  obtain ⟨g,hg,hdg,hle⟩ := hw'.2 j
  refine ⟨g,hg,hdg,?_⟩
  filter_upwards [hle,he j,he' j] with z hz h₁ h₂
  refine hz.trans (Real.sqrt_le_sqrt (add_le_add ?_ ?_))
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2

private theorem scalar_congr {w : X → ℝ} (h : DLSScalarBound 𝒟 2 w b) (he : EqOn w u 𝔹) :
    DLSScalarBound 𝒟 2 u b := by
  have ha : w =ᵐ[μ] u := (ae_restrict_mem measurableSet_ball).mono he
  refine ⟨h.1.ae_eq ha,fun j => ?_⟩
  obtain ⟨g,hg,hd,hle⟩ := h.2 j
  refine ⟨g,hg,?_,hle⟩
  intro φ hφ hc hs
  rw [hd φ hφ hc hs]
  exact congrArg Neg.neg (integral_congr_ae (ha.mono fun _ hz => congrArg (· * _) hz))

private theorem graph_sobolev (hb : ∀ j, MemLp (b j) 2 μ)
    (hV : ∀ a, DLSScalarBound 𝒟 2 (fun z => dist (V z) a) b)
    (h : ∃ K : ℝ≥0, ∀ x ∈ 𝔹, ∀ y ∈ 𝔹, dist (u x) (u y) ≤ K *
      dist (WithLp.toLp 2 (V x,x)) (WithLp.toLp 2 (V y,y))) :
    ∃ c, DLSScalarBound 𝒟 2 u c := by
  let W := WithLp 2 (M × X)
  let : Nonempty W := ⟨WithLp.toLp 2 (V 0,0)⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨K,hK⟩ := h
  obtain ⟨φ,hφ,he⟩ := extend_bound (V:=fun x => WithLp.toLp 2 (V x,x)) hK
  have h' := dls_lipschitz_of_distance_bounds (Ω:=𝒟) isBounded_ball one_le_two
    (fun j => dls_pair_bound_memLp (hb j) (memLp_const (1:ℝ)))
    (denseSeq W) (denseRange_denseSeq W) (fun i => graph_estimate hV _) hφ
  exact ⟨_,scalar_congr h' (fun _ hx => (he _ hx).symm)⟩

/-- Local domination on a compact disk implies the global estimate
for the scalar derivative, even if the controlling map is not injective.
An ambient-coordinate bound is used only to get Sobolev membership.
Weak locality removes this additional term. -/
theorem dls_scalar_bound_of_local (hb : ∀ j, MemLp (b j) 2 μ)
    (hV : ∀ a, DLSScalarBound 𝒟 2 (fun z => dist (V z) a) b)
    (hc : ContinuousOn u 𝔹c)
    (h : ∀ x ∈ 𝔹c, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W ∩ 𝔹, ∀ z ∈ W ∩ 𝔹, dist (u y) (u z) ≤ dist (V y) (V z)) :
    DLSScalarBound 𝒟 2 u b := by
  classical
  choose W ho hw he using h
  let T := (𝔹c : Set X)
  let U (x : T) := W x x.property
  have hsub : T ⊆ ⋃ x : T, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw x hx⟩
  have hco : IsCompact T := isCompact_closedBall _ _
  obtain ⟨δ,hδ,hδ'⟩ := lebesgue_number_lemma_of_metric hco
    (fun x : T => ho x x.property) hsub
  obtain ⟨B,hB⟩ := hco.bddAbove_image hc.norm
  have hB' : ∀ x ∈ 𝔹, ‖u x‖ ≤ B :=
    fun x hx => hB (mem_image_of_mem _ (ball_subset_closedBall hx))
  let K := max 1 (2*B/δ)
  have hK : 1 ≤ K := le_max_left _ _
  have hg : ∃ κ : ℝ≥0, ∀ x ∈ 𝔹, ∀ y ∈ 𝔹, dist (u x) (u y) ≤ κ *
      dist (WithLp.toLp 2 (V x,x)) (WithLp.toLp 2 (V y,y)) := by
    refine ⟨⟨K,zero_le_one.trans hK⟩,?_⟩
    intro x hx y hy
    rw [dls_product_dist]
    change dist (u x) (u y) ≤ K * Real.sqrt (dist (V x) (V y)^2 + dist x y ^ 2)
    by_cases hl : dist x y < δ
    · obtain ⟨w,hw'⟩ := hδ' x (ball_subset_closedBall hx)
      refine (he w w.property x ⟨hw' (mem_ball_self hδ),hx⟩ y
        ⟨hw' (mem_ball'.mpr hl),hy⟩).trans ?_
      exact (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans
        (le_mul_of_one_le_left (by positivity) hK)
    have hk : 2*B ≤ K * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    refine (dist_le_norm_add_norm _ _).trans ?_
    refine (show ‖u x‖ + ‖u y‖ ≤ 2*B from by linarith [hB' x hx,hB' y hy]).trans (hk.trans ?_)
    exact mul_le_mul_of_nonneg_left ((le_of_not_gt hl).trans
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))) (zero_le_one.trans hK)
  obtain ⟨_,hu⟩ := graph_sobolev hb hV hg
  obtain ⟨s,hsc⟩ := hco.elim_finite_subcover U
    (fun x => ho x x.property) hsub
  choose φ hφ hφ' using fun x : T => extend_bound (V:=V) (u:=u) (W:=U x ∩ 𝔹)
    (K:=1) (fun y hy z hz => by rw [NNReal.coe_one,one_mul]; exact he x x.property y hy z hz)
  apply hu.of_countable_coincidence (ι:=↥s) (w:=fun i => φ i.val ∘ V) isBounded_ball one_le_two
  · intro i
    let : Nonempty M := ⟨V 0⟩
    simpa only [NNReal.coe_one,one_mul,Function.comp_def] using
      dls_lipschitz_of_distance_bounds (Ω:=𝒟) isBounded_ball one_le_two hb
        (denseSeq M) (denseRange_denseSeq M) (fun _ => hV _) (hφ i.val)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  obtain ⟨w,hw',hx'⟩ := mem_iUnion₂.mp (hsc (ball_subset_closedBall hx))
  exact ⟨⟨w,hw'⟩,hφ' w x ⟨hx',hx⟩⟩

end LeanGeometry.QValued
