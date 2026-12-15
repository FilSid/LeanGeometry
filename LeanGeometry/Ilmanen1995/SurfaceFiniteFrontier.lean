module

public import LeanGeometry.Ilmanen1995.TriangleFlagComponents
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace

/-! # Finite exceptional sets on a charted surface -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped unitInterval
local notation "Plane" => ℝ × ℝ

namespace FiniteFrontier

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]

private theorem deleted_ball (z : Plane) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  let e := OpenPartialHomeomorph.univBall z r
  have he : ∀ w, w ∈ e.source := by simp [e]
  have h0 : e 0 = z := by simp [e]
  have hB : e.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hb : e '' ({0}ᶜ : Set Plane) = Metric.ball z r \ {z} := by
    rw [← hB]
    ext w
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨e.map_source (he _),fun h ↦ ha (e.injOn (he _) (he _) ((show e a = z from h).trans h0.symm))⟩
    intro hw
    refine ⟨e.symm w,?_,e.right_inv hw.1⟩
    intro hz
    apply hw.2
    exact (e.right_inv hw.1).symm.trans ((congrArg e (show e.symm w = 0 from hz)).trans h0)
  rw [← hb]
  have hd : 1 < Module.rank ℝ Plane := by
    simp
    rw [one_add_one_eq_two]
    exact_mod_cast (show (1 : ℕ) < 2 by decide)
  exact (isConnected_compl_singleton_of_one_lt_rank hd 0).2.image e
    (OpenPartialHomeomorph.continuous_univBall z r).continuousOn

/-- A regular closed subset of a surface cannot have isolated boundary points. -/
private theorem isOpen_of_finite_exception {Z P : Set M} (hZ : IsClosed Z)
    (hd : Z ⊆ closure (interior Z)) (hf : P.Finite)
    (h : ∀ x ∈ Z, x ∉ P → x ∈ interior Z) : IsOpen Z := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_contra hn
  have hni : x ∉ interior Z := fun hi ↦ hn (mem_interior_iff_mem_nhds.mp hi)
  let e := chartAt Plane x
  have hs : x ∈ e.source := mem_chart_source Plane x
  have ht : e x ∈ e.target := e.map_source hs
  have ho : IsOpen (P \ {x})ᶜ := (hf.sdiff.isClosed).isOpen_compl
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht)
    ((e.symm.continuousAt ht).preimage_mem_nhds (ho.mem_nhds
      (show e.symm (e x) ∈ (P \ {x})ᶜ by simp [e.left_inv hs]))))
  let W := e.symm '' Metric.ball (e x) r
  have hw : W ∈ 𝓝 x := by
    simpa [W,e.left_inv hs] using
      e.symm.image_mem_nhds ht (Metric.ball_mem_nhds (e x) hr)
  let U := e.symm '' (Metric.ball (e x) r \ {e x})
  have hu : IsPreconnected U := (deleted_ball _ _ hr).image e.symm
    (e.symm.continuousOn.mono fun z hz ↦ (hb hz.1).1)
  have hsub : W \ {x} ⊆ U := by
    rintro w ⟨⟨z,hz,rfl⟩,hneq⟩
    exact ⟨z,⟨hz, fun he ↦ hneq (by rw [show z = e x from he, e.left_inv hs]; rfl)⟩,rfl⟩
  have hsep : U ⊆ interior Z ∪ Zᶜ := by
    rintro w ⟨z,⟨hz,hne⟩,rfl⟩
    by_cases hz' : e.symm z ∈ Z
    · refine Or.inl (h _ hz' fun hp ↦ (hb hz).2 ⟨hp,?_⟩)
      exact fun he ↦ hne ((e.right_inv (hb hz).1).symm.trans (congrArg e he))
    exact Or.inr hz'
  obtain ⟨w,hi,hw'⟩ := (mem_closure_iff_frequently.mp (hd hx)).and_eventually
    (show ∀ᶠ w in 𝓝 x, w ∈ W from hw) |>.exists
  have hleft := hu.subset_left_of_subset_union isOpen_interior hZ.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsep
    ⟨w,hsub ⟨hw', fun he ↦ hni ((show w = x from he) ▸ hi)⟩,hi⟩
  apply hn
  apply mem_of_superset hw
  intro z hz
  by_cases he : z = x
  · exact he.symm ▸ hx
  exact interior_subset (hleft (hsub ⟨hz,he⟩))

end FiniteFrontier

end LeanGeometry.Ilmanen1995
