module

public import LeanGeometry.Ilmanen1995.TurningHomotopy
public import LeanGeometry.Ilmanen1995.TriangulatedAngles
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! # Turning of triangle edges in a varying positive frame

A continuous frame with positive determinant transforms the constant
coordinate directions of the edges into nonzero tangent directions. Real
angle lifts exist on the whole convex region. Moving the triangle vertices
toward a common point induces a turning homotopy with positive exterior
corners, so the winding is that of the triangle in the constant frame.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped Topology BigOperators ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))

/-- A circle-valued continuous function on a nonempty convex subset of a
normed real space has a continuous real angle lift. -/
public theorem exists_continuous_angle_lift_of_convex
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    (hK : Convex ℝ K) (b : K) (f : C(K, Real.Angle)) :
    ∃ θ : C(K, ℝ), ∀ x, (θ x : Real.Angle) = f x := by
  have : ContractibleSpace K := hK.contractibleSpace ⟨b, b.property⟩
  have : LocallyPathConnectedSpace K := hK.locallyPathConnectedSpace
  let cover : ℝ → Real.Angle := (↑)
  have hc : IsCoveringMap cover := AddCircle.isCoveringMap_coe (2 * Real.pi)
  obtain ⟨θ, ⟨_, hθ⟩, _⟩ :=
    hc.existsUnique_continuousMap_lifts f b (f b).toReal (Real.Angle.coe_toReal _)
  exact ⟨θ, fun x ↦ congrFun hθ x⟩

private theorem continuous_kahler_pair {X : Type*} [TopologicalSpace X]
    {u v : X → E} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ o.kahler (u x) (v x)) := by
  simp only [o.kahler_apply_apply, Complex.real_smul]
  exact (Complex.continuous_ofReal.comp (hu.inner hv)).add
    ((Complex.continuous_ofReal.comp (o.areaForm'.continuous₂.comp (hu.prodMk hv))).mul
      continuous_const)

private theorem continuous_positive_corner {X : Type*} [TopologicalSpace X]
    {u v : X → E} (hu : Continuous u) (hv : Continuous v)
    (hpos : ∀ x, 0 < o.areaForm (u x) (v x)) :
    Continuous (fun x ↦ (o.oangle (u x) (v x)).toReal) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hEq : (fun y ↦ (o.oangle (u y) (v y)).toReal) =
      fun y ↦ Complex.arg (o.kahler (u y) (v y)) := by
    funext y
    rw [Orientation.oangle]
    exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _)
  rw [hEq]
  have him : (o.kahler (u x) (v x)).im = o.areaForm (u x) (v x) := by
    simp [o.kahler_apply_apply, Complex.real_smul]
  have hslit : o.kahler (u x) (v x) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (.inr (him ▸ (hpos x).ne'))
  exact ContinuousAt.comp (x := x) (f := fun y : X ↦ o.kahler (u y) (v y))
    (g := Complex.arg) (Complex.continuousAt_arg hslit) (continuous_kahler_pair o hu hv).continuousAt

/-- A continuous real lift of the angle of a nonzero smooth direction is
smooth on the same set. Locally its increment is the principal angle from
the direction at the base point, where the inner product is positive. -/
public theorem contDiffWithinAt_of_continuous_oangle_lift
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞}
    {s : Set V} {x : V} (hx : x ∈ s) {v : E} (hv : v ≠ 0) {T : V → E} {θ : V → ℝ}
    (hT : ContDiffWithinAt ℝ n T s x) (hne : T x ≠ 0) (hθ : ContinuousWithinAt θ s x)
    (hLift : ∀ᶠ y in 𝓝[s] x, (θ y : Real.Angle) = o.oangle v (T y)) :
    ContDiffWithinAt ℝ n θ s x := by
  let g (y : V) := o.areaForm (T x) (T y) / (‖T x‖ * ‖T y‖)
  have hg : ContDiffWithinAt ℝ n g s x := by
    have harea : ContDiffWithinAt ℝ n (fun y ↦ o.areaForm (T x) (T y)) s x :=
      ((o.areaForm' (T x)).contDiff.contDiffAt).comp_contDiffWithinAt x hT
    exact harea.div (contDiffWithinAt_const.mul (hT.norm ℝ hne))
      (mul_ne_zero (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hne))
  have hg0 : g x = 0 := by simp [g]
  have hφ : ContDiffWithinAt ℝ n (fun y ↦ θ x + Real.arcsin (g y)) s x :=
    contDiffWithinAt_const.add
      ((Real.contDiffAt_arcsin (by rw [hg0]; norm_num) (by rw [hg0]; norm_num)).comp_contDiffWithinAt x hg)
  have hInner : ContinuousWithinAt (fun y ↦ ⟪T x, T y⟫_ℝ) s x :=
    continuousWithinAt_const.inner hT.continuousWithinAt
  have hPos : ∀ᶠ y in 𝓝[s] x, 0 < ⟪T x, T y⟫_ℝ :=
    hInner (isOpen_Ioi.mem_nhds (real_inner_self_pos.mpr hne))
  have hSmall : ∀ᶠ y in 𝓝[s] x, θ y - θ x ∈ Ioo (-Real.pi) Real.pi :=
    (hθ.sub continuousWithinAt_const) (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  have hNearNe : ∀ᶠ y in 𝓝[s] x, T y ≠ 0 :=
    hT.continuousWithinAt (isOpen_ne.mem_nhds hne)
  have hLift0 := hLift.self_of_nhdsWithin hx
  have heq : θ =ᶠ[𝓝[s] x] fun y ↦ θ x + Real.arcsin (g y) := by
    filter_upwards [hLift, hNearNe, hPos, hSmall] with y hy hyn hpos hsmall
    have hmod : ((θ y - θ x : ℝ) : Real.Angle) = o.oangle (T x) (T y) := by
      rw [Real.Angle.coe_sub, hy, hLift0, o.oangle_sub_left hv hne hyn]
    have him : (o.kahler (T x) (T y)).im = o.areaForm (T x) (T y) := by
      simp [o.kahler_apply_apply, Complex.real_smul]
    have hre : (o.kahler (T x) (T y)).re = ⟪T x, T y⟫_ℝ := by
      simp [o.kahler_apply_apply, Complex.real_smul]
    have hreal := congrArg Real.Angle.toReal hmod
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hsmall.1, hsmall.2.le⟩, Orientation.oangle,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (Complex.arg_mem_Ioc _),
      Complex.arg_of_re_nonneg (hre ▸ hpos.le), him, o.norm_kahler] at hreal
    exact (sub_eq_iff_eq_add.mp hreal).trans (add_comm _ _)
  exact hφ.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hx)

/-- The first edge points from vertex zero to vertex one; the following edge
directions are obtained by cyclically indexing the vertices. -/
@[expose] public def triangleEdgeDirection {K : Set E} (p : Fin 3 → K) (i : Fin 3) : E :=
  (p (finRotate 3 i)).val - (p i).val

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)] in
private theorem triangleEdgeDirection_last {K : Set E} (p : Fin 3 → K) :
    triangleEdgeDirection p 2 = -(triangleEdgeDirection p 0 + triangleEdgeDirection p 1) := by
  unfold triangleEdgeDirection
  simp only [finRotate_apply]
  change (p 0).val - (p 2).val = -((p 1).val - (p 0).val + ((p 2).val - (p 1).val))
  abel

private theorem triangleEdgeDirection_positive {K : Set E} (p : Fin 3 → K)
    (hOri : 0 < o.areaForm (triangleEdgeDirection p 0) (triangleEdgeDirection p 1)) (i : Fin 3) :
    0 < o.areaForm (triangleEdgeDirection p i) (triangleEdgeDirection p (finRotate 3 i)) := by
  fin_cases i
  · exact hOri
  · change 0 < o.areaForm (triangleEdgeDirection p 1) (triangleEdgeDirection p 2)
    rw [triangleEdgeDirection_last]
    simpa [← o.areaForm_swap (triangleEdgeDirection p 0) (triangleEdgeDirection p 1)] using hOri
  · change 0 < o.areaForm (triangleEdgeDirection p 2) (triangleEdgeDirection p 0)
    rw [triangleEdgeDirection_last]
    simpa [LinearMap.add_apply, LinearMap.neg_apply,
      ← o.areaForm_swap (triangleEdgeDirection p 0) (triangleEdgeDirection p 1)] using hOri

/-- Continuous angle lifts for the three transformed edge directions can be
chosen on the entire convex material region. Their changes along the edges,
plus the actual principal exterior angles in the varying positive frame,
sum to `2π`. The interpolation stays inside the region. -/
public theorem exists_triangle_frame_turning_lifts
    {K : Set E} (hK : Convex ℝ K) (p : Fin 3 → K) (ref : E) (hRef : ref ≠ 0)
    (A : K → (E →ₗ[ℝ] E))
    (hA : ∀ v : E, Continuous (fun x : K ↦ A x v))
    (hdet : ∀ x, 0 < LinearMap.det (A x))
    (hOri : 0 < o.areaForm (triangleEdgeDirection p 0) (triangleEdgeDirection p 1)) :
    ∃ θ : Fin 3 → C(K, ℝ),
      (∀ i x, (θ i x : Real.Angle) = o.oangle ref (A x (triangleEdgeDirection p i))) ∧
      (∑ i, (θ i (p (finRotate 3 i)) - θ i (p i) +
        (o.oangle (A (p (finRotate 3 i)) (triangleEdgeDirection p i))
          (A (p (finRotate 3 i)) (triangleEdgeDirection p (finRotate 3 i)))).toReal)) = 2 * Real.pi := by
  let next := finRotate 3
  let d := triangleEdgeDirection p
  let q := p 0
  have hpos (x : K) (i : Fin 3) : 0 < o.areaForm (A x (d i)) (A x (d (next i))) :=
    (areaForm_map_pair_pos_iff o (hdet x) _ _).mpr (triangleEdgeDirection_positive o p hOri i)
  have hne (x : K) (i : Fin 3) : A x (d i) ≠ 0 := by
    intro he
    have h := hpos x i
    rw [he, map_zero, LinearMap.zero_apply] at h
    exact lt_irrefl _ h
  have hexists (i : Fin 3) : ∃ θ : C(K, ℝ),
      ∀ x, (θ x : Real.Angle) = o.oangle ref (A x (d i)) := by
    have hc : Continuous (fun x : K ↦ o.oangle ref (A x (d i))) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact ContinuousAt.comp (x := x) (f := fun y : K ↦ (ref, A y (d i)))
        (g := fun z : E × E ↦ o.oangle z.1 z.2)
        (o.continuousAt_oangle hRef (hne x i))
        (continuous_const.prodMk (hA (d i))).continuousAt
    exact exists_continuous_angle_lift_of_convex hK q ⟨_, hc⟩
  choose θ hθ using hexists
  refine ⟨θ, hθ, ?_⟩
  let clamp (t : ℝ) := min 1 (max 0 t)
  have hclamp (t : ℝ) : 0 ≤ clamp t ∧ clamp t ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let move (t : ℝ) (x : K) : K :=
    ⟨(1 - clamp t) • q.val + clamp t • x.val,
      hK q.property x.property (sub_nonneg.mpr (hclamp t).2) (hclamp t).1 (by ring)⟩
  have hclamp_cont : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hm (x : K) : Continuous (fun t ↦ move t x) :=
    (((continuous_const.sub hclamp_cont).smul continuous_const).add
      (hclamp_cont.smul continuous_const)).subtype_mk _
  have hm0 (x : K) : move 0 x = q := Subtype.ext (by simp [move, clamp])
  have hm1 (x : K) : move 1 x = x := Subtype.ext (by simp [move, clamp])
  let s (t : ℝ) (i : Fin 3) := θ i (move t (p i))
  let f (t : ℝ) (i : Fin 3) := θ i (move t (p (next i)))
  let c (t : ℝ) (i : Fin 3) :=
    (o.oangle (A (move t (p (next i))) (d i)) (A (move t (p (next i))) (d (next i)))).toReal
  have hc (i : Fin 3) : Continuous (fun t ↦ c t i) :=
    continuous_positive_corner o ((hA (d i)).comp (hm (p (next i))))
      ((hA (d (next i))).comp (hm (p (next i)))) (fun t ↦ hpos _ i)
  have hMatch (t : ℝ) (i : Fin 3) :
      (c t i : Real.Angle) = ((s t (next i) - f t i : ℝ) : Real.Angle) := by
    let x := move t (p (next i))
    change ((o.oangle (A x (d i)) (A x (d (next i)))).toReal : Real.Angle) =
      ((θ (next i) x - θ i x : ℝ) : Real.Angle)
    rw [Real.Angle.coe_toReal, Real.Angle.coe_sub, hθ, hθ,
      o.oangle_sub_left hRef (hne x i) (hne x (next i))]
  have hturn := sum_tangentAngle_changes_add_corners_eq_of_homotopy next zero_le_one s f c
    (fun i ↦ ((θ i).continuous.comp (hm (p i))).continuousOn)
    (fun i ↦ ((θ i).continuous.comp (hm (p (next i)))).continuousOn)
    (fun i ↦ (hc i).continuousOn) (fun t _ i ↦ hMatch t i)
  simp only [s, f, c, hm0, hm1, sub_self, zero_add] at hturn
  rw [hturn]
  rw [Fin.sum_univ_three]
  change
    (o.oangle (A q (d 0)) (A q (d 1))).toReal +
      (o.oangle (A q (d 1)) (A q (d 2))).toReal +
      (o.oangle (A q (d 2)) (A q (d 0))).toReal = _
  have hlast : A q (d 2) = -(A q (d 0) + A q (d 1)) := by
    change A q (triangleEdgeDirection p 2) = _
    rw [triangleEdgeDirection_last, map_neg, map_add]
  rw [hlast]
  exact triangle_exterior_turns_sum_eq_two_pi o (hpos q 0)

/-- The affine parametrization of a coordinate edge of the triangle. -/
@[expose] public def triangleEdgePoint {K : Set E} (p : Fin 3 → K) (i : Fin 3) (t : ℝ) : E :=
  (1 - t) • (p i).val + t • (p (finRotate 3 i)).val

/-- For smooth frame coordinates, each edge has a real angle lift that is
smooth on the closed parameter interval. The tangent changes and actual
positive corner turns still add up to a single turn. -/
public theorem exists_triangle_edge_turning_lifts {n : WithTop ℕ∞}
    {K : Set E} (hK : Convex ℝ K) (p : Fin 3 → K) (ref : E) (hRef : ref ≠ 0)
    (A : E → (E →ₗ[ℝ] E))
    (hA : ∀ v : E, ContDiffOn ℝ n (fun x ↦ A x v) K)
    (hdet : ∀ x ∈ K, 0 < LinearMap.det (A x))
    (hOri : 0 < o.areaForm (triangleEdgeDirection p 0) (triangleEdgeDirection p 1)) :
    ∃ θ : Fin 3 → ℝ → ℝ,
      (∀ i, ContDiffOn ℝ n (θ i) (Icc 0 1)) ∧
      (∀ i t, t ∈ Icc 0 1 →
        (θ i t : Real.Angle) = o.oangle ref (A (triangleEdgePoint p i t) (triangleEdgeDirection p i))) ∧
      (∑ i, (θ i 1 - θ i 0 + (o.oangle
        (A (p (finRotate 3 i)).val (triangleEdgeDirection p i))
        (A (p (finRotate 3 i)).val (triangleEdgeDirection p (finRotate 3 i)))).toReal)) = 2 * Real.pi := by
  have hA' (v : E) : Continuous (fun x : K ↦ A x.val v) :=
    (hA v).continuousOn.domRestrict
  obtain ⟨θ, hθ, hθturn⟩ := exists_triangle_frame_turning_lifts o hK p ref hRef
    (fun x : K ↦ A x.val) hA' (fun x ↦ hdet x.val x.property) hOri
  have hmem (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 1) : triangleEdgePoint p i t ∈ K :=
    hK (p i).property (p (finRotate 3 i)).property (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let clamp (t : ℝ) := min 1 (max 0 t)
  have hclamp (t : ℝ) : clamp t ∈ Icc 0 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc 0 1) : clamp t = t := by
    rw [show clamp t = min 1 (max 0 t) from rfl, max_eq_right ht.1, min_eq_right ht.2]
  have hclamp_cont : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hAffine (i : Fin 3) : ContDiff ℝ n (triangleEdgePoint p i) :=
    (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const))
  let e (i : Fin 3) (t : ℝ) : K := ⟨triangleEdgePoint p i (clamp t), hmem i _ (hclamp t)⟩
  have he (i : Fin 3) : Continuous (e i) :=
    ((hAffine i).continuous.comp hclamp_cont).subtype_mk _
  let φ (i : Fin 3) (t : ℝ) := θ i (e i t)
  have hφ (i : Fin 3) : Continuous (φ i) := (θ i).continuous.comp (he i)
  have hLift (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 1) :
      (φ i t : Real.Angle) =
        o.oangle ref (A (triangleEdgePoint p i t) (triangleEdgeDirection p i)) := by
    change (θ i (e i t) : Real.Angle) = _
    rw [hθ]
    change o.oangle ref (A (triangleEdgePoint p i (clamp t)) (triangleEdgeDirection p i)) = _
    rw [hclamp_eq ht]
  refine ⟨φ, ?_, hLift, ?_⟩
  · intro i t ht
    let T (s : ℝ) := A (triangleEdgePoint p i s) (triangleEdgeDirection p i)
    have hT : ContDiffOn ℝ n T (Icc 0 1) :=
      (hA (triangleEdgeDirection p i)).comp (hAffine i).contDiffOn (fun s hs ↦ hmem i s hs)
    have hpos := (areaForm_map_pair_pos_iff o (hdet _ (hmem i t ht)) _ _).mpr
      (triangleEdgeDirection_positive o p hOri i)
    have hTne : T t ≠ 0 := by
      intro h
      change A (triangleEdgePoint p i t) (triangleEdgeDirection p i) = 0 at h
      rw [h, map_zero, LinearMap.zero_apply] at hpos
      exact lt_irrefl _ hpos
    exact contDiffWithinAt_of_continuous_oangle_lift o ht hRef
      (hT t ht) hTne (hφ i).continuousWithinAt
      (Filter.mem_of_superset self_mem_nhdsWithin fun s hs ↦ hLift i s hs)
  · have he0 (i : Fin 3) : e i 0 = p i := Subtype.ext (by simp [e, clamp, triangleEdgePoint])
    have he1 (i : Fin 3) : e i 1 = p (finRotate 3 i) :=
      Subtype.ext (by simp [e, clamp, triangleEdgePoint])
    simpa only [φ, he0, he1] using hθturn

/-- A real angle lifting the direction from a unit reference vector gives the
normalized direction in the oriented orthonormal frame. -/
public theorem normalize_eq_frameTangent_of_oangle {ref u : E} (hRef : ‖ref‖ = 1)
    (hu : u ≠ 0) {φ : ℝ} (hφ : (φ : Real.Angle) = o.oangle ref u) :
    NormedSpace.normalize u = frameTangent ref (o.rightAngleRotation ref) φ := by
  have hr : ref ≠ 0 := norm_ne_zero_iff.mp (hRef.symm ▸ one_ne_zero)
  have h := (o.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero hr hu φ).mp hφ.symm
  calc
    NormedSpace.normalize u = ‖u‖⁻¹ • u := rfl
    _ = ‖u‖⁻¹ • ((‖u‖ / ‖ref‖) • o.rotation (φ : Real.Angle) ref) := congrArg _ h
    _ = o.rotation (φ : Real.Angle) ref := by
      rw [hRef, div_one, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    _ = _ := by rw [o.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe, frameTangent]

private theorem principal_oangle_mem_Ioo_of_areaForm_pos {u v : E}
    (h : 0 < o.areaForm u v) : (o.oangle u v).toReal ∈ Ioo 0 Real.pi := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  have him : (o.kahler u v).im = o.areaForm u v := by
    simp [o.kahler_apply_apply, Complex.real_smul]
  have hsin : 0 < Real.Angle.sin (o.oangle u v) := by
    rw [Orientation.oangle, Real.Angle.sin_coe, Complex.sin_arg, him]
    exact div_pos h (norm_pos_iff.mpr (o.kahler_ne_zero hu hv))
  exact Real.Angle.toReal_mem_Ioo_iff_sign_pos.mpr (by
    rw [Real.Angle.sign, sign_eq_one_iff]
    exact hsin)

/-- In the oriented orthonormal frame of a unit reference vector, the
smooth edge phases parameterize the normalized tangents. The principal
corner differences are the actual positive exterior angles, and the edge
changes plus these corner differences make one full turn. -/
public theorem exists_triangle_frameTangent_lifts {n : WithTop ℕ∞}
    {K : Set E} (hK : Convex ℝ K) (p : Fin 3 → K) (ref : E) (hRef : ‖ref‖ = 1)
    (A : E → (E →ₗ[ℝ] E))
    (hA : ∀ v : E, ContDiffOn ℝ n (fun x ↦ A x v) K)
    (hdet : ∀ x ∈ K, 0 < LinearMap.det (A x))
    (hOri : 0 < o.areaForm (triangleEdgeDirection p 0) (triangleEdgeDirection p 1)) :
    ∃ θ : Fin 3 → ℝ → ℝ,
      (∀ i, ContDiffOn ℝ n (θ i) (Icc 0 1)) ∧
      (∀ i t, t ∈ Icc 0 1 → NormedSpace.normalize
        (A (triangleEdgePoint p i t) (triangleEdgeDirection p i)) =
          frameTangent ref (o.rightAngleRotation ref) (θ i t)) ∧
      (∀ i, (((θ (finRotate 3 i) 0 - θ i 1 : ℝ) : Real.Angle)).toReal =
        (o.oangle (A (p (finRotate 3 i)).val (triangleEdgeDirection p i))
          (A (p (finRotate 3 i)).val (triangleEdgeDirection p (finRotate 3 i)))).toReal ∧
          (((θ (finRotate 3 i) 0 - θ i 1 : ℝ) : Real.Angle)).toReal ∈ Ioo 0 Real.pi) ∧
      (∑ i, (θ i 1 - θ i 0 + (((θ (finRotate 3 i) 0 - θ i 1 : ℝ) : Real.Angle)).toReal)) =
        2 * Real.pi := by
  have href : ref ≠ 0 := norm_ne_zero_iff.mp (hRef.symm ▸ one_ne_zero)
  obtain ⟨θ, hSmooth, hLift, hSum⟩ :=
    exists_triangle_edge_turning_lifts o hK p ref href A hA hdet hOri
  let d := triangleEdgeDirection p
  let next := finRotate 3
  have hPos (x : E) (hx : x ∈ K) (i : Fin 3) : 0 < o.areaForm (A x (d i)) (A x (d (next i))) :=
    (areaForm_map_pair_pos_iff o (hdet x hx) _ _).mpr (triangleEdgeDirection_positive o p hOri i)
  have hne (x : E) (hx : x ∈ K) (i : Fin 3) : A x (d i) ≠ 0 := by
    intro h
    have hp := hPos x hx i
    rw [h, map_zero, LinearMap.zero_apply] at hp
    exact lt_irrefl _ hp
  have hEndpoint0 (i : Fin 3) : (θ i 0 : Real.Angle) = o.oangle ref (A (p i).val (d i)) := by
    simpa only [triangleEdgePoint, sub_zero, one_smul, zero_smul, add_zero] using
      hLift i 0 (left_mem_Icc.mpr zero_le_one)
  have hEndpoint1 (i : Fin 3) : (θ i 1 : Real.Angle) = o.oangle ref (A (p (next i)).val (d i)) := by
    simpa only [triangleEdgePoint, sub_self, zero_smul, one_smul, zero_add] using
      hLift i 1 (right_mem_Icc.mpr zero_le_one)
  have hCorner (i : Fin 3) : (((θ (next i) 0 - θ i 1 : ℝ) : Real.Angle)).toReal =
      (o.oangle (A (p (next i)).val (d i)) (A (p (next i)).val (d (next i)))).toReal := by
    rw [Real.Angle.coe_sub, hEndpoint0, hEndpoint1,
      o.oangle_sub_left href (hne _ (p (next i)).property i) (hne _ (p (next i)).property (next i))]
  refine ⟨θ, hSmooth, ?_, ?_, ?_⟩
  · intro i t ht
    apply normalize_eq_frameTangent_of_oangle o hRef _ (hLift i t ht)
    apply hne
    exact hK (p i).property (p (next i)).property (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · intro i
    exact ⟨hCorner i, (hCorner i).symm ▸ principal_oangle_mem_Ioo_of_areaForm_pos o
      (hPos _ (p (next i)).property i)⟩
  · exact (Finset.sum_congr rfl (fun i _ ↦ congrArg (fun a ↦ θ i 1 - θ i 0 + a) (hCorner i))).trans hSum

end LeanGeometry.Ilmanen1995
