module

public import LeanGeometry.Geometry.Kahler.LocalPotentialBound
public import LeanGeometry.Geometry.Kahler.CanonicalCoefficients
public import LeanGeometry.Geometry.Kahler.ConePotential
import LeanGeometry.Geometry.Kahler.CanonicalDensity

/-! # Local bounds for the normalized anticanonical metric

For any component nonzero at the vertex its dual volume yields a
potential with the given curvature. A bounded local representative
of the original current therefore bounds that component's weight.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Real Set Topology
open scoped Manifold ContDiff

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)} {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {o : Y}
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] {r : I → ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Bound every weight component which generates the fibre at the vertex.
No regularity of the local potential on the singular set is required. -/
theorem anticanonical_weight_bounded [T2Space Y] [LocallyCompactSpace Y]
    (hw : IsPositiveForm w) {f : FunR} (heq : hw.ricci + ddC n X f = w)
    (hj : IsEmbedding j)
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((h ∘ j) ∘ e.val.symm) z)
    (hproj : o ∉ range j → ∃ (s : ℕ) (u : Y → Fin s → ℂ), Continuous u ∧ s + 1 < n ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z) ∧
      {y | y ∉ range j ∧ u y = u o}.Finite)
    {U : Set Y} (ho : U ∈ 𝓝 o) (ψ : X → ℝ) (hp : ContinuousOn ψ (j ⁻¹' U))
    {B : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ B)
    (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z ∧ localDDC (ψ ∘ e.val.symm) z = w.val e z)
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsInducing q) (hzero : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r) (hm : 0 < m) (i : I)
    (hi : A.σ i o ≠ 0) :
    ∃ D : ℝ, ∀ᶠ p in 𝓝 o, ∀ x, j x = p →
      let e := achart V x
      |f x - log (metricMatrix w e (e.val x)).det.re +
        log (Complex.normSq ((A.T e (j x) (A.σ i (j x)))⁻¹)) / (m : ℝ)| ≤ D := by
  have hne (y : Y) : A.σ i y ≠ 0 := by
    have hinv : IsInvariant Ψ {z | A.σ i z = 0} := by
      intro t z hz
      change A.σ i z = 0 at hz
      change A.σ i (Ψ t z) = 0
      rw [A.covariance, hz, map_zero, smul_zero]
    have he := Ψ.eq_empty_of_invariant_of_vertex_notMem hq hzero hβ hscale (A.closed i) hinv hi
    exact fun hy ↦ Set.notMem_empty y (he ▸ (show y ∈ {z | A.σ i z = 0} from hy))
  let s (e : Chart n X) (z : V) := A.T e (j (e.val.symm z)) (A.σ i (j (e.val.symm z)))
  obtain ⟨hs,hn,hov⟩ := canonical_frame_of_anticanonical m s (A.holomorphic i)
    (by
      intro e z hz h
      exact hne _ (A.injective e _ (e.val.map_target hz) (h.trans (map_zero _).symm)))
    (by
      intro e g z hz hx
      unfold s
      rw [g.val.left_inv hx]
      exact A.overlap e g z hz hx _)
  obtain ⟨Ω,hflat,hlog⟩ := exists_canonical_density m hm (fun e ↦ (s e)⁻¹) hs hn hov
  obtain ⟨D,hD⟩ := hw.bounded_of_local_potential (hw.ddC_conePotential f Ω heq hflat)
    hj h hc hr hh hproj ho ψ hp hb hd
  refine ⟨D,hD.mono ?_⟩
  intro y hy x hx
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hφ := hw.conePotential_apply f Ω e (e.val.map_source he)
  rw [hlog e _ (e.val.map_source he),Pi.inv_apply] at hφ
  unfold s at hφ
  rw [e.val.left_inv he] at hφ
  have h := hy x hx
  rw [hφ] at h
  exact h

end LeanGeometry.Kahler.IsPositiveForm
