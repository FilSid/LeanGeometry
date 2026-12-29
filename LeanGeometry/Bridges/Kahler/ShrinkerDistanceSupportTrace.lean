/-
Copyright (c) 2026 The DifferentialGeometry contributors.
Adapted from differential-geometry v1.0.0 by Yuan Liao, Ziyang Qin, Jui-Hui Chung,
Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu,
Bennett Chow, and contributors, as credited in its CITATION.cff.
Revision 260d78bde1734eea2c25ed8b015c254d680f481f.
https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f
Original files:
  DifferentialGeometry/Analysis/InnerProductSpace/Trace.lean
  DifferentialGeometry/Geometry/Connection/MetricTrace/LineSplit.lean
Released under the Apache License 2.0. See external/differential-geometry/LICENSE
and external/differential-geometry/NOTICE for the original license and attribution.
Modifications: retain the trace decomposition along a line and its orthogonal complement
and its finite-dimensional linear algebra, in the local Riemannian namespace.
-/
module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Trace in a radial line and its orthogonal complement -/

public section

noncomputable section

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped ContDiff Manifold

namespace LeanGeometry.Riemannian

private theorem trace_inv_gram_mul_eq_sum_orthonormal
    {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module ℝ F]
    (gb φ : LinearMap.BilinForm ℝ F) (u e : ι → F)
    (hspan : ∀ k, e k ∈ Submodule.span ℝ (Set.range u))
    (hON : ∀ k l, gb (e k) (e l) = if k = l then 1 else 0) :
    Matrix.trace ((Matrix.of fun i j => gb (u i) (u j))⁻¹ *
      Matrix.of fun i j => φ (u i) (u j)) =
      ∑ k, φ (e k) (e k) := by
  classical
  choose C hC using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan k)
  let C' : Matrix ι ι ℝ := Matrix.of C
  let G : Matrix ι ι ℝ := Matrix.of fun i j => gb (u i) (u j)
  have hCGC : C' * (G * C'.transpose) = 1 := by
    ext k l
    have h := hON k l
    rw [← hC k, ← hC l] at h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [Matrix.one_apply, ← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, C', G,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : G * C'.transpose * C' = 1 := mul_eq_one_comm.mp hCGC
  have hinv : G⁻¹ = C'.transpose * C' :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact h1)
  rw [hinv, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hC k]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [C']
  simp only [Matrix.of_apply]
  ring

private theorem sum_apply_self_eq_of_orthonormal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : ι → V) (e' : κ → V)
    (heON : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (he'ON : ∀ k l, inner ℝ (e' k) (e' l) = if k = l then 1 else 0)
    (hespan : Submodule.span ℝ (Set.range e) = ⊤)
    (he'span : Submodule.span ℝ (Set.range e') = ⊤) :
    (∑ i, H (e i) (e i)) = ∑ k, H (e' k) (e' k) := by
  classical
  have hONe : Orthonormal ℝ e := orthonormal_iff_ite.mpr heON
  have hONe' : Orthonormal ℝ e' := orthonormal_iff_ite.mpr he'ON
  have hcardι : Fintype.card ι = Module.finrank ℝ V := by
    rw [← finrank_span_eq_card hONe.linearIndependent, hespan]
    simp
  have hcardκ : Fintype.card κ = Module.finrank ℝ V := by
    rw [← finrank_span_eq_card hONe'.linearIndependent, he'span]
    simp
  let eqv : κ ≃ ι := Fintype.equivOfCardEq (hcardκ.trans hcardι.symm)
  let e'' : ι → V := fun i => e' (eqv.symm i)
  have he''ON : ∀ i j, inner ℝ (e'' i) (e'' j) = if i = j then 1 else 0 := by
    intro i j
    rw [show e'' i = e' (eqv.symm i) from rfl, show e'' j = e' (eqv.symm j) from rfl,
      he'ON (eqv.symm i) (eqv.symm j)]
    simp [eqv.symm.injective.eq_iff]
  have hspan'' : ∀ k, e'' k ∈ Submodule.span ℝ (Set.range e) := by
    intro k
    rw [hespan]
    exact Submodule.mem_top
  have h := trace_inv_gram_mul_eq_sum_orthonormal
    (gb := innerₗ V) (φ := H) e e'' hspan'' he''ON
  have hG : (Matrix.of fun i j => (innerₗ V) (e i) (e j)) = 1 := by
    ext i j
    simpa [Matrix.one_apply] using heON i j
  rw [hG] at h
  have hleft : (∑ i, H (e i) (e i)) = ∑ i, H (e'' i) (e'' i) := by
    simpa [Matrix.trace] using h
  calc
    (∑ i, H (e i) (e i)) = ∑ i, H (e'' i) (e'' i) := hleft
    _ = ∑ k, H (e' k) (e' k) := by
        simpa [e''] using eqv.symm.sum_comp (fun k => H (e' k) (e' k))

theorem sum_apply_self_eq_line_add_orthogonalBasis
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hb_symm : ∀ x y, b x y = b y x)
    (hb_pos : ∀ x, x ≠ 0 → 0 < b x x)
    (z : V) (hz : z ≠ 0) (v : κ → V)
    (hLI : LinearIndependent ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) =
      LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {z}))
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : ι → V)
    (heON : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hespan : Submodule.span ℝ (Set.range e) = ⊤) :
    (∑ i, H (e i) (e i)) = (b z z)⁻¹ * H z z +
      Matrix.trace ((Matrix.of fun a c => b (v a) (v c))⁻¹ *
        Matrix.of fun a c => H (v a) (v c)) := by
  classical
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => b x y
      conj_inner_symm := by
        intro x y
        rw [hb_symm y x]
        simp
      re_inner_nonneg := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hb_pos x hx).le
      add_left := by
        intro x y z
        change b (x + y) z = b x z + b y z
        rw [map_add]
        rfl
      smul_left := by
        intro x y r
        change b (r • x) y = r * b x y
        rw [map_smul]
        rfl
      definite := by
        intro x hx
        by_contra h
        exact (ne_of_gt (hb_pos x h)) hx }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y, inner ℝ x y = b x y := fun x y => rfl
  let W : Submodule ℝ V := LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {z})
  let u : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let e0 : V := (Real.sqrt (b z z))⁻¹ • z
  have hbzz_pos : 0 < b z z := hb_pos z hz
  have : 0 < Real.sqrt (b z z) := Real.sqrt_pos.mpr hbzz_pos
  have he0 : b e0 e0 = 1 := by
    have hc : ((Real.sqrt (b z z))⁻¹) ^ 2 * b z z = 1 := by
      rw [inv_pow, Real.sq_sqrt hbzz_pos.le]
      field_simp [hbzz_pos.ne']
    simpa [e0, map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc] using hc
  have hzperp (i : Fin (Module.finrank ℝ W)) : b z (u i : V) = 0 := by
    exact (LinearMap.BilinForm.mem_orthogonal_iff (B := b)
      (N := Submodule.span ℝ {z}) (m := (u i : V))).mp (u i).property
      z (Submodule.mem_span_singleton_self z)
  have he0u (i : Fin (Module.finrank ℝ W)) : b e0 (u i : V) = 0 := by
    rw [show e0 = (Real.sqrt (b z z))⁻¹ • z from rfl, map_smul, LinearMap.smul_apply,
      hzperp i, smul_zero]
  have huON (i j : Fin (Module.finrank ℝ W)) :
      b (u i : V) (u j : V) = if i = j then 1 else 0 := by
    rw [← hinner, ← Submodule.coe_inner]
    exact (orthonormal_iff_ite.mp u.orthonormal) i j
  let e' : Option (Fin (Module.finrank ℝ W)) → V :=
    fun o => Option.rec e0 (fun i => (u i : V)) o
  have he'ON : ∀ o p, b (e' o) (e' p) = if o = p then 1 else 0 := by
    intro o p
    cases o with
    | none =>
        cases p with
        | none => simpa [e'] using he0
        | some j => simpa [e'] using he0u j
    | some i =>
        cases p with
        | none =>
            simpa [e', hb_symm (u i : V) e0] using he0u i
        | some j => simpa [e'] using huON i j
  have hb_nondegen : b.Nondegenerate := by
    constructor
    · intro x hx
      by_contra h
      exact (ne_of_gt (hb_pos x h)) (hx x)
    · intro y hy
      by_contra h
      exact (ne_of_gt (hb_pos y h)) (hy y)
  have hWdim : Module.finrank ℝ W + 1 = Module.finrank ℝ V := by
    have hrank := LinearMap.BilinForm.finrank_orthogonal (B := b) hb_nondegen
      (Submodule.span ℝ {z})
    rw [finrank_span_singleton hz] at hrank
    change Module.finrank ℝ W = Module.finrank ℝ V - 1 at hrank
    have : 0 < Module.finrank ℝ V :=
      Module.finrank_pos_iff.mpr ⟨z, ⟨0, hz⟩⟩
    omega
  have hcard' : Fintype.card (Option (Fin (Module.finrank ℝ W))) = Module.finrank ℝ V := by
    simp [Fintype.card_option, hWdim]
  have hONe' : Orthonormal ℝ e' := by
    rw [orthonormal_iff_ite]
    exact he'ON
  have he'span : Submodule.span ℝ (Set.range e') = ⊤ :=
    hONe'.linearIndependent.span_eq_top_of_card_eq_finrank' hcard'
  have heON' : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    rw [hinner]
    exact heON i j
  have he'ON' : ∀ o p, inner ℝ (e' o) (e' p) = if o = p then 1 else 0 := by
    intro o p
    rw [hinner]
    exact he'ON o p
  have hsum_eq : (∑ i, H (e i) (e i)) = ∑ o, H (e' o) (e' o) :=
    sum_apply_self_eq_of_orthonormal H e e' heON' he'ON' hespan he'span
  have hoption : (∑ o, H (e' o) (e' o)) =
      H e0 e0 + ∑ i, H (u i : V) (u i : V) := by
    rw [Fintype.sum_option]
  have hH0 : H e0 e0 = (b z z)⁻¹ * H z z := by
    have hc : ((Real.sqrt (b z z))⁻¹) ^ 2 * b z z = 1 := by
      rw [inv_pow, Real.sq_sqrt hbzz_pos.le]
      field_simp [hbzz_pos.ne']
    have hcc : ((Real.sqrt (b z z))⁻¹) ^ 2 = (b z z)⁻¹ := by
      field_simp [hbzz_pos.ne'] at hc ⊢
      linarith
    simp only [e0, map_smul]
    rw [LinearMap.smul_apply]
    simp only [smul_eq_mul]
    rw [show ((Real.sqrt (b z z))⁻¹ * ((Real.sqrt (b z z))⁻¹ * H z z)) =
        (((Real.sqrt (b z z))⁻¹) ^ 2) * H z z by ring, hcc]
  have hcardκ : Fintype.card κ = Module.finrank ℝ W := by
    rw [← finrank_span_eq_card hLI, hspan]
  let eqvW : κ ≃ Fin (Module.finrank ℝ W) :=
    Fintype.equivOfCardEq (by simpa using hcardκ)
  let u' : κ → V := fun k => (u (eqvW k) : V)
  have hu'ON : ∀ k l, b (u' k) (u' l) = if k = l then 1 else 0 := by
    intro k l
    rw [show u' k = (u (eqvW k) : V) from rfl,
      show u' l = (u (eqvW l) : V) from rfl, huON (eqvW k) (eqvW l)]
    simp [eqvW.injective.eq_iff]
  have hWsum' : (∑ k, H (u' k) (u' k)) =
      Matrix.trace ((Matrix.of fun a c => b (v a) (v c))⁻¹ *
        Matrix.of fun a c => H (v a) (v c)) := by
    have h := trace_inv_gram_mul_eq_sum_orthonormal
      (gb := b) (φ := H) v u'
      (by
        intro k
        rw [hspan]
        exact (u (eqvW k)).property)
      (by
        intro k l
        exact hu'ON k l)
    simpa using h.symm
  have hWsum : (∑ i, H (u i : V) (u i : V)) = ∑ k, H (u' k) (u' k) := by
    simpa [u'] using (eqvW.sum_comp (fun i => H (u i : V) (u i : V))).symm
  calc
    (∑ i, H (e i) (e i)) = ∑ o, H (e' o) (e' o) := hsum_eq
    _ = H e0 e0 + ∑ i, H (u i : V) (u i : V) := hoption
    _ = (b z z)⁻¹ * H z z +
        Matrix.trace ((Matrix.of fun a c => b (v a) (v c))⁻¹ *
          Matrix.of fun a c => H (v a) (v c)) := by
        rw [hH0, hWsum, hWsum']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {Hm : Type*} [TopologicalSpace Hm]
variable {I : ModelWithCorners Real E Hm}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]

theorem trace_eq_line_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (Z : TangentSpace I x)
    (V : ι → TangentSpace I x)
    (H :
      TensorField.Tensor0SSpace
        (𝕜 := Real) (E := E) (H := Hm)
        (I := I) (M := M) 2 x)
    (hZ : 0 < g.inner x Z Z)
    (hperp : ∀ i, g.inner x Z (V i) = 0)
    (hLI : LinearIndependent Real V)
    (hcard :
      Fintype.card ι = Module.finrank Real E - 1) :
    let G : Matrix ι ι Real :=
      Matrix.of fun i j => g.inner x (V i) (V j)
    let A : Matrix ι ι Real :=
      Matrix.of fun i j =>
        H (vec2 (I := I) (V i) (V j))
    metricTracePair0SAt (I := I) g H
      =
        (g.inner x Z Z)⁻¹ *
          H (vec2 (I := I) Z Z)
        + Matrix.trace (G⁻¹ * A) := by
  classical
  dsimp only
  let b := (g.inner x).toBilinForm
  let Hb : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun a =>
        { toFun := fun c => H (vec2 (I := I) a c)
          map_add' := by
            intro c1 c2
            have h := H.map_update_add (vec2 (I := I) a 0) 1 c1 c2
            have h1 : Function.update (vec2 (I := I) a 0) 1 (c1 + c2) =
                vec2 (I := I) a (c1 + c2) := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            have h2 : Function.update (vec2 (I := I) a 0) 1 c1 =
                vec2 (I := I) a c1 := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            have h3 : Function.update (vec2 (I := I) a 0) 1 c2 =
                vec2 (I := I) a c2 := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            rw [h1, h2, h3] at h
            exact h
          map_smul' := by
            intro r c
            have h := H.map_update_smul (vec2 (I := I) a 0) 1 r c
            have h1 : Function.update (vec2 (I := I) a 0) 1 (r • c) =
                vec2 (I := I) a (r • c) := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            have h2 : Function.update (vec2 (I := I) a 0) 1 c =
                vec2 (I := I) a c := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            rw [h1, h2] at h
            exact h }
      map_add' := by
        intro a1 a2
        ext c
        have h := H.map_update_add (vec2 (I := I) 0 c) 0 a1 a2
        have h1 : Function.update (vec2 (I := I) 0 c) 0 (a1 + a2) =
            vec2 (I := I) (a1 + a2) c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        have h2 : Function.update (vec2 (I := I) 0 c) 0 a1 =
            vec2 (I := I) a1 c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        have h3 : Function.update (vec2 (I := I) 0 c) 0 a2 =
            vec2 (I := I) a2 c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        rw [h1, h2, h3] at h
        exact h
      map_smul' := by
        intro r a
        ext c
        have h := H.map_update_smul (vec2 (I := I) 0 c) 0 r a
        have h1 : Function.update (vec2 (I := I) 0 c) 0 (r • a) =
            vec2 (I := I) (r • a) c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        have h2 : Function.update (vec2 (I := I) 0 c) 0 a =
            vec2 (I := I) a c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        rw [h1, h2] at h
        exact h }
  have hHbil : ∀ a c : TangentSpace I x, Hb a c = H (vec2 (I := I) a c) := by
    intro a c
    rfl
  have hZne : Z ≠ 0 := by
    intro h
    rw [h] at hZ
    simp at hZ
  have hb_nondegen : b.Nondegenerate := by
    constructor
    · intro y hy
      by_contra h
      exact (ne_of_gt (g.pos x y h)) (hy y)
    · intro y hy
      by_contra h
      exact (ne_of_gt (g.pos x y h)) (hy y)
  have hVle : Submodule.span ℝ (Set.range V) ≤
      LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {Z}) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change ∀ w ∈ Submodule.span ℝ {Z}, b w (V i) = 0
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    simp [b, hperp i]
  have hVdim : Module.finrank ℝ (Submodule.span ℝ (Set.range V)) =
      Module.finrank ℝ E - 1 := by
    rw [finrank_span_eq_card hLI, hcard]
  have hWdim : Module.finrank ℝ
      (LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {Z})) =
      Module.finrank ℝ E - 1 := by
    have hrank := LinearMap.BilinForm.finrank_orthogonal (B := b) hb_nondegen
      (Submodule.span ℝ {Z})
    rw [finrank_span_singleton hZne] at hrank
    change Module.finrank ℝ (b.orthogonal (Submodule.span ℝ {Z})) =
      Module.finrank ℝ E - 1 at hrank
    exact hrank
  have hspan : Submodule.span ℝ (Set.range V) =
      LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {Z}) :=
    Submodule.eq_of_le_of_finrank_eq hVle (hVdim.trans hWdim.symm)
  obtain ⟨basis, hbasisON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have htraceON : metricTracePair0SAt (I := I) g H =
      ∑ i, Hb (basis i) (basis i) := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x))))
      (metricInverseInBasis_of_orthonormal (I := I) g basis hbasisON) H]
    simp [identityInvMetric, diagonalInvMetric, hHbil]
  have hgen := sum_apply_self_eq_line_add_orthogonalBasis
    (V := TangentSpace I x) (b := b) (fun a c => g.symm x a c)
    (fun v hv => g.pos x v hv) Z hZne V hLI hspan Hb basis hbasisON basis.span_eq
  rw [← htraceON] at hgen
  simpa [b, hHbil, ContinuousLinearMap.toBilinForm_apply] using hgen

end LeanGeometry.Riemannian
