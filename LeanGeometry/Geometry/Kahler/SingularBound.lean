module

public import LeanGeometry.Geometry.Kahler.LeviPenalty
import LeanGeometry.Geometry.Kahler.FiberMaximum
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic.Linarith

/-! # Bounding strictly plurisubharmonic weights near singular points

Use a projection u with finite fibres on the singular set. A single
additional equation separates each regular point from the singular
set. Since the number of functions is strictly less than the complex
dimension, a penalty pulled back along these functions preserves a
strictly positive Levi direction. This gives uniform bounds on an
ambient neighborhood without extending any holomorphic function.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Filter Set Topology
open scoped Manifold ContDiff

variable {n s : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (Fin n → ℂ) X] {j : X → Y}
local notation "V" => (Fin n → ℂ)

private theorem penalty_eq {ι : Type*} [Fintype ι] {a b : ι → ℂ}
    (h : ∑ i, ‖a i - b i‖ ^ 2 = 0) : a = b := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg ‖a i - b i‖)).mp h i (Finset.mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

/-- The upper bound uses the singular fibre over the given point only.
The potential need not be defined at any singular point. -/
theorem boundedAbove_of_finite_singular_fiber [T2Space Y] [LocallyCompactSpace Y]
    (hj : IsEmbedding j) {o : Y}
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (hc : Continuous h) (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((h ∘ j) ∘ e.val.symm) z)
    {u : Y → Fin s → ℂ} (hu : Continuous u) (hn : s + 1 < n)
    (hu' : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z)
    (hfin : {y | y ∉ range j ∧ u y = u o}.Finite)
    {U : Set Y} (ho : U ∈ 𝓝 o) (p : X → ℝ) (hp : ContinuousOn p (j ⁻¹' U))
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (p ∘ e.val.symm) z ∧ ∀ v : V, v ≠ 0 →
        0 < localDDC (p ∘ e.val.symm) z ![v, Complex.I • v]) :
    ∃ D : ℝ, ∀ᶠ y in 𝓝 o, ∀ x, j x = y → p x ≤ D := by
  classical
  let S := {y | y ∉ range j ∧ u y = u o} \ {o}
  have hs : Sᶜ ∈ 𝓝 o := (show S.Finite from hfin.sdiff).isClosed.isOpen_compl.mem_nhds
    (fun h ↦ h.2 rfl)
  obtain ⟨K,hko,hks,hk⟩ := local_compact_nhds (inter_mem ho hs)
  have hsep (y : Y) (hy : y ∈ K \ interior K) (he : u y = u o) : y ∈ range j := by
    by_contra hny
    have hne : y ≠ o := fun hyo ↦ hy.2 (hyo ▸ mem_interior_iff_mem_nhds.mpr hko)
    exact (hks hy.1).2 ⟨⟨hny,he⟩,hne⟩
  let P := Function.extend j p (fun _ ↦ 0)
  have he (x : X) : P (j x) = p x := hj.injective.extend_apply _ _ x
  have hcP : ContinuousOn P (K ∩ range j) := by
    rw [← image_preimage_eq_inter_range, hj.isInducing.continuousOn_image_iff,
      show P ∘ j = p from funext he]
    exact hp.mono (fun _ hx ↦ (hks hx).1)
  have hR : IsOpen (range j) := by
    rw [show range j = h ⁻¹' ({0} : Set (ι → ℂ))ᶜ from Set.ext fun y ↦ (hr y).symm]
    exact isClosed_singleton.isOpen_compl.preimage hc
  suffices hb : ∃ D : ℝ, ∀ᶠ y in 𝓝 o, y ∈ range j → P y ≤ D by
    obtain ⟨D,hD⟩ := hb
    exact ⟨D,hD.mono fun y hy x hx ↦ by subst y; rw [← he]; exact hy (mem_range_self x)⟩
  apply boundedAbove_of_fiber_maximum hk hko hR hu hsep hcP
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ((hr x).mpr hx.2)
  let L (y : Y) : Option (Fin s) → ℂ
    | none => h y i
    | some k => u y k
  have hL : Continuous L := by
    apply continuous_pi
    rintro (_|k)
    · exact (continuous_apply i).comp hc
    · exact (continuous_apply k).comp hu
  let Q (y : Y) := ∑ k, ‖L y k - L x k‖ ^ 2
  have hQ : Continuous Q := by unfold Q; fun_prop
  refine ⟨Q,hQ,fun y ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _),by simp [Q],?_,?_⟩
  · intro y _ hy
    have hxy : L y = L x := penalty_eq hy
    refine ⟨(hr y).mp ?_,funext fun k ↦ congrFun hxy (some k)⟩
    intro h0
    exact hi ((congrFun hxy none).symm.trans (congrFun h0 i))
  rintro A _ ⟨hy,⟨y,rfl⟩⟩ hmax
  let e := achart V y
  let z := e.val y
  have hye : y ∈ e.val.source := mem_chart_source _ _
  have hz : z ∈ e.val.target := e.val.map_source hye
  have hyz : e.val.symm z = y := e.val.left_inv hye
  have hld : ContDiffAt ℂ 2 ((L ∘ j) ∘ e.val.symm) z := by
    apply contDiffAt_pi.mpr
    rintro (_|k)
    · exact contDiffAt_pi.mp (hh e z hz) i
    · exact contDiffAt_pi.mp (hu' e z hz) k
  obtain ⟨hdp,hpos⟩ := hd e z hz (by rw [hyz]; exact (hks (interior_subset hy)).1)
  have hs' : Fintype.card (Option (Fin s)) < n := by simpa using hn
  apply not_isLocalMax_of_levi_penalty hs' hld hdp hpos A (L x)
  have hmax' : IsLocalMax (fun z ↦ P z - A * Q z) ((j ∘ e.val.symm) z) := by
    rwa [Function.comp_apply,hyz]
  have ht := hmax'.comp_continuous (hj.continuous.continuousAt.comp (e.val.continuousAt_symm hz))
  simpa only [Function.comp_def,he] using ht

end LeanGeometry.Kahler
