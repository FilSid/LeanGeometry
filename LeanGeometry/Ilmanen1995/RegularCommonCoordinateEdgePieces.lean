module

public import LeanGeometry.Ilmanen1995.RegularBallCoordinateCirclePeriods
public import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides
public import LeanGeometry.Ilmanen1995.RegularBallComplexScores
public import LeanGeometry.Ilmanen1995.MaterialFinalFaces
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
import all LeanGeometry.Ilmanen1995.CoordinateCircleArrangement
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Genuine regular circle and slit parametrizations in the common face chart -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Function Set Topology
open scoped ContDiff Topology Real

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

private theorem complex_curve_regular_comp_line {f : ℝ → ℂ} {l r t : ℝ}
    (h : ContDiffAt ℝ 2 f (lineMap l r t) ∧ deriv f (lineMap l r t) ≠ 0)
    (hlr : l ≠ r) :
    ContDiffAt ℝ 2 (f ∘ lineMap l r) t ∧ deriv (f ∘ lineMap l r) t ≠ 0 := by
  refine ⟨h.1.comp t (contDiff_lineMap l r).contDiffAt,?_⟩
  rw [((h.1.differentiableAt (by decide)).hasDerivAt.scomp t
    (hasDerivAt_lineMap (a := l) (b := r))).deriv]
  exact smul_ne_zero (sub_ne_zero.mpr hlr.symm) h.2

private theorem normalized_circle_jet (c : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    let curve (s : ℝ) := coordinateCircle c r ((2 * π) * s - π)
    ContDiffAt ℝ 2 curve t ∧ deriv curve t ≠ 0 := by
  intro curve
  let angle (s : ℝ) := (2 * π) * s - π
  let z (s : ℝ) := (angle s : ℂ) * Complex.I
  have hC : ContDiff ℝ 2 curve := by
    change ContDiff ℝ 2 (fun t ↦ c + r • Complex.exp (z t))
    apply contDiff_const.add
    have hZ : ContDiff ℝ 2 z :=
      (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const
    exact hZ.cexp.const_smul r
  have hAngle : HasDerivAt angle (2 * π) t := by
    simpa [angle] using ((hasDerivAt_id t).const_mul (2 * π)).sub_const π
  have hD : HasDerivAt z ((↑(2 * π) : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hAngle).mul_const _
  change ContDiffAt ℝ 2 curve t ∧ deriv (fun t ↦ c+r • Complex.exp (z t)) t ≠ 0
  refine ⟨hC.contDiffAt,?_⟩
  have hWhole : HasDerivAt (fun s : ℝ ↦ c + r • Complex.exp (z s))
      (r • (Complex.exp (z t) * ((↑(2 * π) : ℂ) * Complex.I))) t :=
    ((hD.cexp).const_smul r).const_add c
  rw [hWhole.deriv]
  exact smul_ne_zero hr.ne' (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
      Complex.I_ne_zero))

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

/-- The native periodic circle phase reads C² with nonzero velocity in
every actual chart containing the material point. The output keeps the
original normalized phase of the chosen coordinate circle. -/
public theorem coordinateCirclePeriod_materialChart_regular
    (i : Fin D.n) (j : ℕ) {t : ℝ}
    (ht : D.coordinateCirclePeriod i t ∈ (S.charts j).source) :
    ContDiffAt ℝ 2 (materialComplexChart (S.charts j) ∘ D.coordinateCirclePeriod i) t ∧
      deriv (materialComplexChart (S.charts j) ∘ D.coordinateCirclePeriod i) t ≠ 0 := by
  let k := D.chartIndex i
  let a := S.charts k
  let b := S.charts j
  let τ := a.symm.trans b
  let L := Complex.equivRealProdCLM
  let γ (s : ℝ) : ℂ :=
    coordinateCircle (D.center i) (D.radius i) ((2 * π) * s - π)
  let η := L ∘ γ
  have hSrcγ : ∀ t : ℝ, γ t ∈ (materialComplexChart a).target := fun t ↦
    D.target i (Metric.sphere_subset_closedBall
      (coordinateCircle_mem_sphere (D.center i) (D.radius_pos i).le _))
  have hRead (s : ℝ) : D.coordinateCirclePeriod i s = a.symm (η s) := rfl
  have hτSrc : η t ∈ τ.source := by
    have h₁ : η t ∈ a.target := (mem_materialComplexChart_target_iff a _).mp (hSrcγ t)
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨h₁,?_⟩
    change a.symm (η t) ∈ b.source
    rwa [← hRead t]
  have hτC : ContDiffAt ℝ 2 τ (η t) :=
    (S.transitions k j).contDiffAt (τ.open_source.mem_nhds hτSrc)
  have hτd := hτC.differentiableAt (by decide : (2 : ℕ∞ω) ≠ 0)
  have hInvC : ContDiffAt ℝ 2 τ.symm (τ (η t)) :=
    (S.transitions j k).contDiffAt (τ.open_target.mem_nhds (τ.map_source hτSrc))
  have hBi : Bijective (fderiv ℝ τ (η t)) := by
    simpa only [OpenPartialHomeomorph.symm_symm] using
      bijective_fderiv_symm_of_differentiableAt τ.symm hτSrc
        (hInvC.differentiableAt (by decide : (2 : ℕ∞ω) ≠ 0)) hτd
  obtain ⟨hγC,hγd⟩ := normalized_circle_jet (D.center i) (D.radius_pos i) t
  have hηC : ContDiffAt ℝ 2 η t := L.contDiff.contDiffAt.comp t hγC
  have hηD : HasDerivAt η (L (deriv γ t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hγC.differentiableAt (by decide)).hasDerivAt
  have hEq : (materialComplexChart b ∘ D.coordinateCirclePeriod i) =
      (L.symm ∘ τ ∘ η) := rfl
  rw [hEq]
  have hD := L.symm.hasFDerivAt.comp_hasDerivAt t (hτd.hasFDerivAt.comp_hasDerivAt t hηD)
  refine ⟨L.symm.contDiff.contDiffAt.comp t (hτC.comp t hηC),?_⟩
  rw [hD.deriv]
  intro h0
  change L.symm ((fderiv ℝ τ (η t)) (L (deriv γ t))) = 0 at h0
  have h1 : (fderiv ℝ τ (η t)) (L (deriv γ t)) = 0 :=
    L.symm.injective (h0.trans (map_zero L.symm).symm)
  have h2 : L (deriv γ t) = 0 :=
    hBi.injective (h1.trans (map_zero (fderiv ℝ τ (η t))).symm)
  exact hγd (L.injective (h2.trans (map_zero L).symm))

/-- The common refinement of a coordinate-circle edge retains the
regular physical chart readout at every closed parameter, including old
and new endpoints. Both affine subdivisions are the actual stored ones. -/
public theorem commonRefined_coordinateCircle_materialChart_regular
    {ι : Type*} {γ : ι → ℝ → M} {a b : ι → ℝ} {B : ι → Set M}
    {n : ι → ℕ} {p : ∀ i, Fin (n i+1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b B n p)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
    {q : ∀ i, Fin (m i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)
    (i : Fin D.n) (d : Σ i : ι, Fin (n i)) (hi : γ d.1 = D.coordinateCirclePeriod i)
    (k : Fin (m (Sum.inl d))) (j : ℕ) :
    let η := periodicGraphEdgePath (Sum.elim (periodicGraphEdgePath γ p) F.path) q ⟨Sum.inl d,k⟩
    ∀ t ∈ I, η t ∈ (S.charts j).source →
      ContDiffAt ℝ 2 (materialComplexChart (S.charts j) ∘ η) t ∧
      deriv (materialComplexChart (S.charts j) ∘ η) t ≠ 0 := by
  intro η t _ ht
  let f := materialComplexChart (S.charts j) ∘ D.coordinateCirclePeriod i
  let u : ℝ →ᵃ[ℝ] ℝ := lineMap (p d.1 d.2.castSucc) (p d.1 d.2.succ)
  let v : ℝ →ᵃ[ℝ] ℝ := lineMap (q (Sum.inl d) k.castSucc) (q (Sum.inl d) k.succ)
  have hu : p d.1 d.2.castSucc ≠ p d.1 d.2.succ :=
    (graph.increasing d.1 Fin.castSucc_lt_succ).ne
  have hv : q (Sum.inl d) k.castSucc ≠ q (Sum.inl d) k.succ :=
    ((data.ordered (Sum.inl d)).2.1 Fin.castSucc_lt_succ).ne
  have hRead : η = (D.coordinateCirclePeriod i) ∘ u ∘ v := by
    change (γ d.1 ∘ u) ∘ v = _
    rw [hi,Function.comp_assoc]
  have hsrc : D.coordinateCirclePeriod i (u (v t)) ∈ (S.charts j).source := by
    simpa only [hRead,Function.comp_apply] using ht
  have h := D.coordinateCirclePeriod_materialChart_regular i j hsrc
  have h' := complex_curve_regular_comp_line (f := f) h hu
  have h'' := complex_curve_regular_comp_line h' hv
  simpa only [hRead,← Function.comp_assoc] using h''

end RegularBallCoordinateArrangement

namespace MaterialFaceSlitFamily

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)

include data in
/-- In the common original face chart a refined slit is locally the
actual parametrized straight chord, with nonzero speed on its whole
closed interval. This includes both endpoint germs. -/
public theorem commonRefined_slit_faceChart_affine_regular
    (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length)
    (e : Fin (n (Sum.inr ⟨f,k⟩))) :
    let η := periodicGraphEdgePath (Sum.elim α F.path) p ⟨Sum.inr ⟨f,k⟩,e⟩
    ∃ a b : ℂ, a ≠ b ∧ ∀ t ∈ I,
      (F.chart f ∘ η) =ᶠ[𝓝 t] (lineMap a b : ℝ → ℂ) ∧
      ContDiffAt ℝ 2 (F.chart f ∘ η) t ∧ deriv (F.chart f ∘ η) t = b-a := by
  intro η
  let i : ι ⊕ F.Cut := Sum.inr ⟨f,k⟩
  let l := p i e.castSucc
  let r := p i e.succ
  let Q : ℝ →ᵃ[ℝ] ℂ := lineMap ((F.cuts f)[k.val]).1 ((F.cuts f)[k.val]).2
  let a := Q l
  let b := Q r
  have hAff (t : ℝ) : η t = (F.chart f).symm (lineMap a b t) := by
    change (F.chart f).symm (Q (lineMap l r t)) = _
    rw [Q.apply_lineMap]
  have hAB : a ≠ b := by
    intro h
    have he : η 0 = η 1 := by rw [hAff,hAff,lineMap_apply_zero,lineMap_apply_one,h]
    have h := (data.embed ⟨i,e⟩).injective (a₁ := (0 : unitInterval)) (a₂ := 1) he
    exact zero_ne_one (congrArg Subtype.val h)
  refine ⟨a,b,hAB,fun t ht ↦ ?_⟩
  have hu : lineMap l r t ∈ I :=
    (convex_Icc (0 : ℝ) 1).lineMap_mem (data.node_mem_unitInterval i e.castSucc)
      (data.node_mem_unitInterval i e.succ) ht
  have hTarget : lineMap a b t ∈ (F.chart f).target := by
    rw [← Q.apply_lineMap]
    exact F.segment_target f k (lineMap_mem_segment ℝ _ _ hu)
  have hNear : ∀ᶠ u in 𝓝 t, lineMap a b u ∈ (F.chart f).target :=
    lineMap_continuous.continuousAt.preimage_mem_nhds ((F.chart f).open_target.mem_nhds hTarget)
  have hEq : (F.chart f ∘ η) =ᶠ[𝓝 t] (lineMap a b : ℝ → ℂ) := by
    filter_upwards [hNear] with s hs
    change F.chart f (η s) = _
    rw [hAff,(F.chart f).right_inv hs]
  exact ⟨hEq,(contDiff_lineMap a b).contDiffAt.congr_of_eventuallyEq hEq,
    hEq.deriv_eq.trans (hasDerivAt_lineMap (a := a) (b := b)).deriv⟩

end MaterialFaceSlitFamily

/-- The actual directed shore inherits C² regularity from its stored
undirected interval, with the precise `slitDirectedEdgePath` convention
also at both endpoints. -/
public theorem regular_materialChart_directed_edge
    {M : Type*} (p : M → ℂ) (η : ℝ → M) (b : Bool)
    (h : ∀ t ∈ I, ContDiffAt ℝ 2 (p ∘ η) t ∧ deriv (p ∘ η) t ≠ 0) :
    let γ (t : ℝ) := η (if b then 1-t else t)
    (∀ t : unitInterval,
      γ t.val = slitDirectedEdgePath (fun _ : Unit ↦ fun s : unitInterval ↦ η s.val) ((),b) t) ∧
      ∀ t ∈ I, ContDiffAt ℝ 2 (p ∘ γ) t ∧ deriv (p ∘ γ) t ≠ 0 := by
  cases b
  · exact ⟨fun _ ↦ rfl,h⟩
  · refine ⟨fun _ ↦ rfl,fun t ht ↦ ?_⟩
    let L : ℝ →ᵃ[ℝ] ℝ := lineMap 1 0
    have hL (t : ℝ) : (lineMap (1 : ℝ) 0 : ℝ →ᵃ[ℝ] ℝ) t = 1-t := by
      rw [lineMap_apply_ring']
      ring
    have hMem : L t ∈ I := by
      change (lineMap (1 : ℝ) 0 : ℝ →ᵃ[ℝ] ℝ) t ∈ I
      rw [hL]
      exact Icc.mem_iff_one_sub_mem.mp ht
    have h' := complex_curve_regular_comp_line (f := p ∘ η) (l := 1) (r := 0) (t := t)
      (h (L t) hMem) one_ne_zero
    change ContDiffAt ℝ 2 (fun t ↦ p (η (1-t))) t ∧ deriv (fun t ↦ p (η (1-t))) t ≠ 0
    simpa only [Function.comp_def,hL] using h'

end LeanGeometry.Ilmanen1995
