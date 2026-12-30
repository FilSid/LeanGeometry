module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Order.Floor.Ring

/-! # Uniform bounds for circle stabilizers

On a compact set disjoint from the fixed locus of a circle action,
there are no arbitrarily short nontrivial periods. Small arcs therefore
meet each stabilizer in at most one point.
-/

public section
namespace LeanGeometry

open Filter Set Metric MulAction
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]

private theorem eventually_no_short_period {x : X} (hx : ∃ a : Circle, a • x ≠ x) :
    ∀ᶠ p : ℝ × X in 𝓝 (0, x), Circle.exp p.1 • p.2 = p.2 → p.1 = 0 := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨s,rfl⟩ := Circle.exp_surjective a
  have hc : Continuous (fun p : ℝ × X ↦ Circle.exp p.1 • p.2) :=
    (Circle.exp.continuous.comp continuous_fst).smul continuous_snd
  have hne : ∀ᶠ p : ℝ × X in 𝓝 (s, x), Circle.exp p.1 • p.2 ≠ p.2 :=
    (hc.continuousAt.ne_iff_eventually_ne continuousAt_snd).mp ha
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hne
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [prod_mem_nhds (ball_mem_nhds 0 hr) hV] with p hp
  obtain ⟨t,y⟩ := p
  intro hfix
  by_contra ht
  have ht' := abs_pos.mpr ht
  have htr : |t| < r := by simpa only [mem_ball, Real.dist_eq, sub_zero] using hp.1
  have hmem : Circle.exp |t| ∈ stabilizer Circle y := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      exact hfix
    rw [abs_of_nonpos h, Circle.exp_neg]
    exact (stabilizer Circle y).inv_mem hfix
  -- Approximate a time moving x by an integral multiple of this period.
  let m := ⌊s / |t|⌋
  have hnear : (m : ℝ) * |t| ∈ U := by
    apply hsub
    rw [mem_ball, dist_comm, Real.dist_eq, abs_of_nonneg (Int.sub_floor_div_mul_nonneg s ht')]
    exact (Int.sub_floor_div_mul_lt s ht').trans htr
  have hpow := (stabilizer Circle y).zpow_mem hmem m
  rw [← Circle.exp_intCast_mul] at hpow
  exact (hUV (show ((m : ℝ) * |t|, y) ∈ U ×ˢ V from ⟨hnear, hp.2⟩)) hpow

private theorem exists_finite_arc_cover (U : Set Circle) (hU : U ∈ 𝓝 1) :
    ∃ (s : Finset Circle) (c : Circle → s), ∀ a b, c a = c b → a / b ∈ U := by
  have h (g : Circle) : ∃ V ∈ 𝓝 g, ∀ a ∈ V, ∀ b ∈ V, a / b ∈ U := by
    have ht : Tendsto (fun p : Circle × Circle ↦ p.1 / p.2) (𝓝 (g,g)) (𝓝 1) := by
      simpa only [Pi.div_apply, div_self'] using!
        (continuous_fst.div' continuous_snd : Continuous (fun p : Circle × Circle ↦ p.1 / p.2))
          |>.tendsto (g,g)
    obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp (ht hU)
    exact ⟨S ∩ T, inter_mem hS hT, fun a ha b hb ↦ hST (show (a,b) ∈ S ×ˢ T from ⟨ha.1,hb.2⟩)⟩
  choose V hV hdiv using h
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover V hV
  have hm (a : Circle) : ∃ i : s, a ∈ V i := by
    obtain ⟨i,hi,ha⟩ := mem_iUnion₂.mp (show a ∈ ⋃ i ∈ s, V i by rw [hs]; trivial)
    exact ⟨⟨i,hi⟩,ha⟩
  choose c hc using hm
  refine ⟨s,c,fun a b he ↦ hdiv (c a) a (hc a) b ?_⟩
  rw [he]
  exact hc b

/-- For any continuous circle action the stabilizers on a compact set
without global fixed points are finite cyclic of uniformly bounded order.
The compact set need not be invariant. -/
theorem exists_bound_stabilizer_circle_of_no_fixedPoint {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ a : Circle, a • x ≠ x) :
    ∃ N : ℕ, ∀ x ∈ K, Finite (stabilizer Circle x) ∧ IsCyclic (stabilizer Circle x) ∧
      Nat.card (stabilizer Circle x) ≤ N := by
  let U := {a : Circle | ∀ x ∈ K, a • x = x → a = 1}
  have hU : U ∈ 𝓝 1 := by
    rw [← Circle.exp_zero, ← isLocalHomeomorph_circleExp.map_nhds_eq 0]
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, Circle.exp t • x = x → t = 0 :=
      hK.eventually_forall_of_forall_eventually fun x hx ↦ eventually_no_short_period (h x hx)
    exact ht.mono fun t hₜ x hx he ↦ (congrArg Circle.exp (hₜ x hx he)).trans Circle.exp_zero
  obtain ⟨s,c,hc⟩ := exists_finite_arc_cover U hU
  refine ⟨Nat.card s, fun x hx ↦ ?_⟩
  let H := stabilizer Circle x
  have hi : Function.Injective (fun a : H ↦ c a) := by
    intro a b hab
    apply Subtype.ext
    exact div_eq_one.mp (hc a b hab x hx (H.div_mem a.property b.property))
  let : Finite H := Finite.of_injective _ hi
  exact ⟨this, isCyclic_of_injective_ringHom (Circle.coeHom.comp H.subtype)
    (Circle.coe_injective.comp Subtype.val_injective), Nat.card_le_card_of_injective _ hi⟩

end LeanGeometry
