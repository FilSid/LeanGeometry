module

public import LeanGeometry.Geometry.Kahler.EmbeddedRegular

/-! # Regular values of the embedded quotient under the descended flow

The submersion condition is tested over the whole fiber in the
analytic charts of the regular locus. Transport a target chart back
to the original fiber and differentiate equivariance. Surjectivity
of a composition implies surjectivity of its outer differential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter Set Topology
open scoped ContDiff

variable {n k d : ℕ} {X Y : Type*} [TopologicalSpace Y]
local notation "V(" m ")" => (Fin m → ℂ)
variable {p : Y → V(d)} {y : Y}

/-- A regular value is a regular point of the base over which the
projection has surjective differential at every point of the fiber. -/
@[expose] def regularValues (n k : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace V(n) X] (π : X → Y) (p : Y → V(d)) : Set Y :=
  {y | y ∈ regularBase p k ∧ ∀ g : OpenPartialHomeomorph Y V(k), IsEmbeddedChartAt p g y →
    ∀ (e : Chart n X) z, z ∈ e.val.target → π (e.val.symm z) = y →
      Surjective (fderiv ℂ (g ∘ π ∘ e.val.symm) z)}

/-- A projection holomorphic in ambient coordinates is holomorphic in
any analytic base chart at the image point. -/
theorem IsEmbeddedChartAt.differentiableAt_comp {g : OpenPartialHomeomorph Y V(k)}
    {u : V(n) → Y} {z : V(n)} (hg : IsEmbeddedChartAt p g (u z))
    (hu : ContinuousAt u z) (hd : DifferentiableAt ℂ (p ∘ u) z) :
    DifferentiableAt ℂ (g ∘ u) z := by
  obtain ⟨l, hl, he⟩ := hg.2.2
  exact ((hl.differentiableAt (by simp)).comp z hd).congr_of_eventuallyEq
    (he.symm.comp_tendsto hu)

variable [TopologicalSpace X] [ChartedSpace V(n) X] {π : X → Y}
    {Φ : Flow ℝ X} {Ψ : Flow ℝ Y}

/-- Equivariance preserves regular values on the embedded base.
Only the ambient coordinate germs of the descended action are needed. -/
theorem regularValues_invariant (hπ : Continuous π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (he : ∀ t x, π (Φ t x) = Ψ t (π x))
    (hΨ : ∀ t y, HasHolomorphicGerm p (Ψ t) y) (k : ℕ) :
    IsInvariant Ψ (regularValues n k π p) := by
  intro t y hy
  refine ⟨(mem_regularBase_flow_iff hΨ t).mpr hy.1, ?_⟩
  intro g hg e z hz hz'
  have hg₀ := hg.transport hΨ (-t)
  rw [← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply] at hg₀
  let x := Φ (-t) (e.val.symm z)
  let a := achart V(n) x
  have hx : x ∈ a.val.source := mem_chart_source _ _
  have hax : a.val x ∈ a.val.target := a.val.map_source hx
  have h₁ : π (a.val.symm (a.val x)) = y := by
    rw [a.val.left_inv hx]
    simp only [x, he, hz', ← Ψ.map_add, neg_add_cancel, Ψ.map_zero_apply]
  have hs := hy.2 _ hg₀ a _ hax h₁
  have h₂ : Φ t (a.val.symm (a.val x)) = e.val.symm z := by
    rw [a.val.left_inv hx]
    exact (Φ.toHomeomorph t).apply_symm_apply _
  have hmem : Φ t (a.val.symm (a.val x)) ∈ e.val.source := by
    rw [h₂]
    exact e.val.map_target hz
  let P := e.val ∘ Φ t ∘ a.val.symm
  let Q := g ∘ π ∘ e.val.symm
  let b := (Ψ.toHomeomorph (-t)).symm.toOpenPartialHomeomorph.trans g
  have hP : DifferentiableAt ℂ P (a.val x) := hΦ t a e _ hax hmem
  have hPz : P (a.val x) = z := by simp only [P, comp_apply, h₂, e.val.right_inv hz]
  have hQ : DifferentiableAt ℂ Q z := by
    have hg' : IsEmbeddedChartAt p g ((π ∘ e.val.symm) z) := by rwa [comp_apply, hz']
    exact hg'.differentiableAt_comp (hπ.continuousAt.comp (e.val.continuousAt_symm hz)) (hh e z hz)
  have hQ' : HasFDerivAt Q (fderiv ℂ Q z) (P (a.val x)) := by
    rw [hPz]
    exact hQ.hasFDerivAt
  have hid : Q ∘ P =ᶠ[𝓝 (a.val x)] (b ∘ π ∘ a.val.symm) := by
    have hc := (Φ.continuous_toFun t).continuousAt.comp (a.val.continuousAt_symm hax)
    filter_upwards [hc.eventually (e.val.open_source.eventually_mem hmem)] with w hw
    change g (π (e.val.symm (e.val (Φ t (a.val.symm w))))) = g (Ψ (- -t) (π (a.val.symm w)))
    change Φ t (a.val.symm w) ∈ e.val.source at hw
    rw [e.val.left_inv hw, he, neg_neg]
  have hd := (hQ'.comp _ hP.hasFDerivAt).congr_of_eventuallyEq hid.symm
  change Surjective (fderiv ℂ (b ∘ π ∘ a.val.symm) (a.val x)) at hs
  rw [hd.fderiv] at hs
  intro v
  obtain ⟨u, hu⟩ := hs v
  exact ⟨fderiv ℂ P (a.val x) u, hu⟩

/-- Flow descent, holomorphicity on the full embedded analytic base
and invariance of the regular values, with one common witness. -/
theorem existsUnique_descended_analytic_flow (Φ : Flow ℝ X)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    (hπ : IsQuotientMap π) (p : Y → Fin d → ℂ) (hp : IsEmbedding p) (hdesc : HasAnalyticDescent n π p)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ ((p ∘ π) ∘ e.val.symm) z)
    {I : Type*} (m : I → ℕ) (F : I → Type*) [∀ i, TopologicalSpace (F i)]
    [∀ i, ChartedSpace (Fin (m i) → ℂ) (F i)] [∀ i, CompactSpace (F i)]
    [∀ i, PreconnectedSpace (F i)] (u : ∀ i, F i → X) (hu : ∀ i, Continuous (u i))
    (hd : ∀ i (a : Chart (m i) (F i)) (e : Chart n X) z, z ∈ a.val.target →
      u i (a.val.symm z) ∈ e.val.source → DifferentiableAt ℂ (e.val ∘ u i ∘ a.val.symm) z)
    (hchain : ∀ x y, π x = π y →
      Relation.ReflTransGen (fun a b ↦ ∃ i, a ∈ range (u i) ∧ b ∈ range (u i)) x y) :
    ∃! Ψ : Flow ℝ Y, (∀ t x, π (Φ t x) = Ψ t (π x)) ∧
      (∀ t y, HasHolomorphicGerm p (Ψ t) y) ∧ ∀ k, IsInvariant Ψ (regularValues n k π p) := by
  obtain ⟨P, hP, huP⟩ := existsUnique_descended_flow Φ hΦ hπ p hp.injective hh m F u hu hd hchain
  have hhol := hdesc.hasHolomorphicGerm_of_flow hp.continuous hh hΦ hP
  exact ⟨P, ⟨hP, hhol, regularValues_invariant hπ.continuous hh hΦ hP hhol⟩,
    fun Q hQ ↦ huP Q hQ.1⟩

end LeanGeometry.Kahler
