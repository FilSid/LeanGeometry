module

public import LeanGeometry.Ilmanen1995.ShrinkerGraphMaximum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Contact of shrinker graph limits from disjoint material sheets

For Ilmanen (1995), Theorem 2. Both sheets here are viewed in a common
coordinate system. Injectivity on the approximating surfaces separates
the heights. The ordering may change with the index. Almost-everywhere
convergence suffices to give a single weak ordering for the two limits.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology

local notation "P" => ℝ × ℝ

variable {Ω : Set P} {u v : P → ℝ} {ι M E : Type*} {l : Filter ι} [l.NeBot]
    {F G : ι → P → ℝ}

private theorem le_on_of_ae_le_graph (ho : IsOpen Ω)
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (h : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω, u x ≤ v x) :
    ∀ x ∈ Ω, u x ≤ v x := by
  have he : (fun x ↦ min (u x) (v x)) =ᵐ[(Measure.addHaar : Measure P).restrict Ω] u :=
    h.mono fun _ hx ↦ min_eq_left hx
  have hmin := Measure.eqOn_open_of_ae_eq he ho (hu.inf hv) hu
  intro x hx
  exact min_eq_left_iff.mp (hmin hx)

/-- Two continuous limits of disjoint continuous graphs on a connected
open set are ordered. The exceptional sets for height convergence can
differ, and no common ordering of the approximating graphs is required. -/
public theorem ordered_of_ae_limits_disjoint_graphs
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (hF : ∀ j, ContinuousOn (F j) Ω) (hG : ∀ j, ContinuousOn (G j) Ω)
    (hd : ∀ᶠ j in l, ∀ x ∈ Ω, F j x ≠ G j x)
    (hf : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ F j x) l (𝓝 (u x)))
    (hg : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ G j x) l (𝓝 (v x))) :
    (∀ x ∈ Ω, u x ≤ v x) ∨ (∀ x ∈ Ω, v x ≤ u x) := by
  by_cases hex : ∃ x ∈ Ω, Tendsto (fun j ↦ F j x) l (𝓝 (u x)) ∧
      Tendsto (fun j ↦ G j x) l (𝓝 (v x)) ∧ u x < v x
  · obtain ⟨x,hx,hfx,hgx,hlt⟩ := hex
    left
    apply le_on_of_ae_le_graph ho hu hv
    filter_upwards [hf,hg,ae_restrict_mem ho.measurableSet] with y hfy hgy hy
    apply le_of_tendsto_of_tendsto hfy hgy
    filter_upwards [hd,hfx.eventually_lt hgx hlt] with j hj hjx
    by_contra! hjy
    obtain ⟨w,hw,he⟩ := hc.intermediate_value₂ hx hy (hF j) (hG j) hjx.le hjy.le
    exact hj w hw he
  · right
    apply le_on_of_ae_le_graph ho hv hu
    filter_upwards [hf,hg,ae_restrict_mem ho.measurableSet] with y hfy hgy hy
    exact le_of_not_gt fun h ↦ hex ⟨y,hy,hfy,hgy,h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃L[ℝ] P × ℝ)
    {η : ι → M → E} {a b : ι → Set M}

/-- Two classical shrinker graphs at time `-1` that meet in a common
orthonormal chart coincide if they arise as a.e. height limits of graphs
covered by disjoint material patches of the same embeddings. Only the
injectivity of each embedding and the stated graph inclusions are used. -/
public theorem eqOn_of_ae_embedded_shrinker_graph_limits
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hF : ∀ j, ContinuousOn (F j) Ω) (hG : ∀ j, ContinuousOn (G j) Ω)
    (hpatch : ∀ᶠ j in l, Injective (η j) ∧ Disjoint (a j) (b j) ∧
      (∀ x ∈ Ω, e.symm (x, F j x) ∈ η j '' a j) ∧
      (∀ x ∈ Ω, e.symm (x, G j x) ∈ η j '' b j))
    (hf : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ F j x) l (𝓝 (u x)))
    (hg : ∀ᵐ x ∂(Measure.addHaar : Measure P).restrict Ω,
      Tendsto (fun j ↦ G j x) l (𝓝 (v x)))
    {z : P} (hz : z ∈ Ω) (he : u z = v z) : EqOn u v Ω := by
  have hd : ∀ᶠ j in l, ∀ x ∈ Ω, F j x ≠ G j x := by
    filter_upwards [hpatch] with j hj
    obtain ⟨hi,hab,ha,hb⟩ := hj
    intro x hx heq
    obtain ⟨p,hp,hfp⟩ := ha x hx
    obtain ⟨q,hq,hgq⟩ := hb x hx
    rw [heq] at hfp
    have hpq := hi (hfp.trans hgq.symm)
    exact disjoint_left.mp hab hp (hpq.symm ▸ hq)
  rcases ordered_of_ae_limits_disjoint_graphs ho hc hu.1.continuousOn hv.1.continuousOn
      hF hG hd hf hg with h | h
  · exact (eqOn_of_ordered_classicalShrinkerGraphs ho hc hv hu h hz he.symm).symm
  · exact eqOn_of_ordered_classicalShrinkerGraphs ho hc hu hv h hz he

/-- Pointwise version of the contact theorem for embedded material sheets. -/
public theorem eqOn_of_embedded_shrinker_graph_limits
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : IsClassicalShrinkerGraphOn u Ω) (hv : IsClassicalShrinkerGraphOn v Ω)
    (hF : ∀ j, ContinuousOn (F j) Ω) (hG : ∀ j, ContinuousOn (G j) Ω)
    (hpatch : ∀ᶠ j in l, Injective (η j) ∧ Disjoint (a j) (b j) ∧
      (∀ x ∈ Ω, e.symm (x, F j x) ∈ η j '' a j) ∧
      (∀ x ∈ Ω, e.symm (x, G j x) ∈ η j '' b j))
    (hf : ∀ x ∈ Ω, Tendsto (fun j ↦ F j x) l (𝓝 (u x)))
    (hg : ∀ x ∈ Ω, Tendsto (fun j ↦ G j x) l (𝓝 (v x)))
    {z : P} (hz : z ∈ Ω) (he : u z = v z) : EqOn u v Ω :=
  eqOn_of_ae_embedded_shrinker_graph_limits e ho hc hu hv hF hG hpatch
    ((ae_restrict_mem ho.measurableSet).mono hf)
    ((ae_restrict_mem ho.measurableSet).mono hg) hz he

end LeanGeometry.Ilmanen1995
