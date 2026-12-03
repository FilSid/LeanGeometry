module

public import LeanGeometry.Huisken1990.InducedMeasure
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Finite material coordinates of a compact boundaryless manifold

Shrink a native manifold chart to an interior Euclidean ball, reparametrize
that ball by all of Euclidean space, and take a finite subcover. -/

namespace LeanGeometry.Huisken1990

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

variable {n : ℕ} {P : Type*} [TopologicalSpace P]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "X" => Fin n → ℝ
local notation "I" => 𝓘(ℝ, V)
local notation "IX" => 𝓘(ℝ, X)
variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P]

private theorem exists_total_chart (p : P) :
    ∃ c : OpenPartialHomeomorph X P, c.source = univ ∧ p ∈ c.target ∧
      ContMDiff IX I ∞ c ∧ ContMDiffOn I IX ∞ c.symm c.target := by
  let e := chartAt V p
  have hep : p ∈ e.source := mem_chart_source V p
  have he := e.map_source hep
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target _ he
  let B := OpenPartialHomeomorph.univBall (e p) r
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let A := T.toHomeomorph.toOpenPartialHomeomorph
  let c := (A.trans B).trans e.symm
  have hB (v : V) : B v ∈ ball (e p) r := by
    rw [← OpenPartialHomeomorph.univBall_target (e p) hr]
    exact B.map_source (by simp [B, OpenPartialHomeomorph.univBall_source])
  have hsrc : c.source = univ := by
    ext x
    simp [c, A, B, OpenPartialHomeomorph.univBall_source]
    exact hball (hB (T x))
  have hc0 : c 0 = p := by
    change e.symm (B (T 0)) = p
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, e.left_inv hep]
  refine ⟨c, hsrc, hc0 ▸ c.map_source (by rw [hsrc]; trivial), ?_, ?_⟩
  · intro x
    have h1 : ContMDiffAt IX I ∞ T x := T.contDiff.contMDiff.contMDiffAt
    have h2 : ContMDiffAt I I ∞ B (T x) :=
      OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt
    have h3 : ContMDiffAt I I ∞ e.symm (B (T x)) :=
      contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (hball (hB _)))
    change ContMDiffAt IX I ∞ (e.symm ∘ (B ∘ T)) x
    exact h3.comp x (h2.comp x h1)
  · intro q hq
    have hq' : q ∈ e.source ∧ e q ∈ B.target ∧ B.symm (e q) ∈ A.target := by
      simpa [c, OpenPartialHomeomorph.trans_target, and_assoc] using hq
    have h1 : ContMDiffAt I I ∞ e q :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hq'.1)
    have hin : e q ∈ ball (e p) r := (OpenPartialHomeomorph.univBall_target (e p) hr) ▸ hq'.2.1
    have h2 : ContMDiffAt I I ∞ B.symm (e q) :=
      (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn).contMDiffAt
        (isOpen_ball.mem_nhds hin)
    exact (T.symm.contDiff.contMDiff.contMDiffAt.comp q (h2.comp q h1)).contMDiffWithinAt

/-- Every compact smooth manifold without boundary has a finite cover by
total smooth material coordinates; transitions are obtained from native
manifold charts. The inverse on each chart image is smooth. -/
public theorem exists_materialCoordinates [CompactSpace P] [MeasurableSpace P] [BorelSpace P] :
    ∃ (m : ℕ) (C : MaterialCoordinates m n P),
      (∀ i, IsOpenEmbedding (C.chart i)) ∧ (∀ i, ContMDiff IX I ∞ (C.chart i)) ∧
      ∀ i, ∃ z : P → X, LeftInverse z (C.chart i) ∧ ContMDiffOn I IX ∞ z (range (C.chart i)) := by
  classical
  choose c hs hp hc hinv using (exists_total_chart (n := n) (P := P))
  have hr (p : P) : range (c p) = (c p).target := by
    simpa [hs p] using (c p).image_source_eq_target
  obtain ⟨s, hcover⟩ := isCompact_univ.elim_finite_subcover (fun p => range (c p))
    (fun p => (hr p) ▸ (c p).open_target)
    (fun p _ => mem_iUnion.mpr ⟨p, (hr p).symm ▸ hp p⟩)
  let f := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let q (i : Fin s.card) : P := (f i : s)
  let C : MaterialCoordinates s.card n P := {
    chart i := c (q i)
    embedding i := ((c (q i)).isOpenEmbedding (hs _)).measurableEmbedding
    cover p := by
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hcover (mem_univ p))
      obtain ⟨hz',hp'⟩ := mem_iUnion.mp hz
      exact ⟨f.symm ⟨z,hz'⟩, by simpa [q] using hp'⟩
    overlap_open i j := ((c (q j)).isOpenEmbedding (hs _)).isOpen_range.preimage
      ((c (q i)).isOpenEmbedding (hs _)).continuous
    transition i j := (c (q j)).symm ∘ c (q i)
    coordinate i j x hx := (c (q j)).right_inv ((hr _ ) ▸ hx)
    differentiable i j x hx := by
      have h1 := ((hinv (q j)).contMDiffAt ((c (q j)).open_target.mem_nhds ((hr _ ) ▸ hx))).comp
        x ((hc (q i)).contMDiffAt)
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp) }
  exact ⟨_, C, fun i => (c (q i)).isOpenEmbedding (hs _), fun i => hc (q i), fun i =>
    ⟨(c (q i)).symm, fun x => (c (q i)).left_inv (by rw [hs]; trivial),
      (hr _).symm ▸ hinv (q i)⟩⟩

end
end LeanGeometry.Huisken1990
