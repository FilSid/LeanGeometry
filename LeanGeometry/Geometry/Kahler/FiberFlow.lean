module

public import LeanGeometry.Geometry.Kahler.CompactHolomorphic
public import Mathlib.Dynamics.Flow
public import Mathlib.Logic.Relation
import Mathlib.Topology.CompactOpen

/-! # Flow descent along chains of compact holomorphic images

For the flow descent in Xu–Zhang §2, use the affine coordinates on
the base and the maximum principle on every member of a chain. The
quotient property yields joint continuity of the descended action.
No regularity of the base is needed at this step.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Topology Function

variable {n d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y}

/-- A continuous real flow preserving the fibers of a quotient map
induces a unique continuous flow on the quotient. -/
theorem existsUnique_quotient_flow (Φ : Flow ℝ X) (hπ : IsQuotientMap π)
    (hf : ∀ t x y, π x = π y → π (Φ t x) = π (Φ t y)) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) := by
  obtain ⟨s, hs⟩ := hπ.surjective.hasRightInverse
  let P := fun (t : ℝ) (y : Y) ↦ π (Φ t (s y))
  have he (t : ℝ) (x : X) : π (Φ t x) = P t (π x) := hf t _ _ (hs _).symm
  have hc : Continuous (uncurry P) := by
    apply hπ.continuous_lift_prod_right
    change Continuous (fun p : ℝ × X ↦ P p.1 (π p.2))
    simp_rw [← he]
    exact hπ.continuous.comp Φ.cont'
  have ha (t r : ℝ) (y : Y) : P (t + r) y = P t (P r y) := by
    obtain ⟨x, rfl⟩ := hπ.surjective y
    rw [← he (t + r) x, Φ.map_add, he t (Φ r x), he r x]
  have h0 (y : Y) : P 0 y = y := by
    obtain ⟨x, rfl⟩ := hπ.surjective y
    rw [← he, Φ.map_zero_apply]
  refine ⟨⟨P, hc, ha, h0⟩, he, fun Ψ hΨ ↦ Flow.ext fun t y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ.surjective y
  exact (hΨ t x).symm.trans (he t x)

variable [ChartedSpace (Fin n → ℂ) X]

/-- A holomorphic flow descends uniquely to a quotient with separating
holomorphic affine coordinates when any two points in each fiber are
joined by a finite chain of compact connected holomorphic images.
The indexing and the dimensions of the source manifolds are arbitrary. -/
theorem existsUnique_descended_flow (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ) (hp : Injective p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    {I : Type*} (m : I → ℕ) (F : I → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, ChartedSpace (Fin (m i) → ℂ) (F i)] [∀ i, CompactSpace (F i)]
    [∀ i, PreconnectedSpace (F i)] (u : ∀ i, F i → X) (hu : ∀ i, Continuous (u i))
    (hd : ∀ i (a : Chart (m i) (F i)) (e : Chart n X) z, z ∈ a.val.target →
      u i (a.val.symm z) ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u i ∘ a.val.symm) z)
    (hchain : ∀ x y, π x = π y →
      Relation.ReflTransGen (fun a b ↦ ∃ i, a ∈ range (u i) ∧ b ∈ range (u i)) x y) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) := by
  apply existsUnique_quotient_flow Φ hπ
  intro t x y hxy
  have ht (e : Chart n X) (z) (hz : z ∈ e.val.target) :
      DifferentiableAt ℂ ((p ∘ π ∘ Φ t) ∘ e.val.symm) z :=
    differentiableAt_comp_chart hh ((Φ.continuous_toFun t).continuousAt.comp
      (e.val.continuousAt_symm hz)) (fun q hq ↦ hΦ t e q z hz hq)
  have hi (i : I) (a : Chart (m i) (F i)) (z) (hz : z ∈ a.val.target) :
      DifferentiableAt ℂ (((p ∘ π ∘ Φ t) ∘ u i) ∘ a.val.symm) z :=
    differentiableAt_comp_chart ht ((hu i).continuousAt.comp
      (a.val.continuousAt_symm hz)) (fun e he ↦ hd i a e z hz he)
  have h := hchain x y hxy
  clear hxy
  induction h with
  | refl => rfl
  | tail _ h ih =>
    rcases h with ⟨i, ⟨v, rfl⟩, ⟨w, rfl⟩⟩
    exact ih.trans (hp (eq_of_compact_holomorphic (hi i) v w))

/-- A single compact holomorphic image covering each fiber supplies
the chain condition, including when different fibers have different
dimensions. -/
theorem existsUnique_descended_flow_of_cover (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ) (hp : Injective p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    (m : Y → ℕ) (F : Y → Type*) [∀ y, TopologicalSpace (F y)]
    [∀ y, ChartedSpace (Fin (m y) → ℂ) (F y)] [∀ y, CompactSpace (F y)]
    [∀ y, PreconnectedSpace (F y)] (u : ∀ y, F y → X) (hu : ∀ y, Continuous (u y))
    (hd : ∀ y (a : Chart (m y) (F y)) (e : Chart n X) z, z ∈ a.val.target →
      u y (a.val.symm z) ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u y ∘ a.val.symm) z)
    (hcover : ∀ y x, π x = y → ∃ v, u y v = x) :
    ∃! Ψ : Flow ℝ Y, ∀ t x, π (Φ t x) = Ψ t (π x) :=
  existsUnique_descended_flow Φ hΦ hπ p hp hh m F u hu hd fun x y h ↦
    .single ⟨π y, hcover _ x h, hcover _ y rfl⟩

end LeanGeometry.Kahler
