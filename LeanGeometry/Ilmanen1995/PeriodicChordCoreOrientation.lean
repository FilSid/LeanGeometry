module

public import LeanGeometry.Ilmanen1995.PeriodicChordCoreIncidence
public import LeanGeometry.Ilmanen1995.OrientedPlanarMesh
public import LeanGeometry.Ilmanen1995.PeriodicCollarBandOrientation
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The orientation of a smooth collar triangle at a straight core edge -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Filter Geometry Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "I" => Icc (0 : ℝ) 1
local notation "Circle₁" => AddCircle (1 : ℝ)

private theorem chord_axis_derivative
    {f : Plane → Plane} {p q : Plane} {L : Plane →L[ℝ] Plane}
    (hF : HasFDerivAt f L ((1 / 2 : ℝ), 0))
    (hEdge : ∀ t ∈ I, f (t, 0) = lineMap p q t) :
    L (1, 0) = q - p := by
  have hAxis : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) (1 / 2) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hChord : HasDerivAt (fun t : ℝ ↦ lineMap p q t) (q - p) (1 / 2) := by
    have h := ((hasDerivAt_id (1 / 2 : ℝ)).smul_const (q - p)).add_const p
    simpa only [id_eq, one_smul, lineMap_apply_module'] using h
  have hEq : (fun t : ℝ ↦ lineMap p q t) =ᶠ[𝓝 (1 / 2)]
      (fun t : ℝ ↦ f (t, 0)) := by
    have hNear : ∀ᶠ t : ℝ in 𝓝 (1 / 2), t ∈ I := Icc_mem_nhds (by norm_num) (by norm_num)
    exact hNear.mono fun t ht ↦ (hEdge t ht).symm
  exact (hF.comp_hasDerivAt (1 / 2) hAxis).unique (hChord.congr_of_eventuallyEq hEq.symm)

private theorem cross_ratio_coordinates (p q c x : Plane)
    (h : planarEdgeCross (q - p) (c - p) ≠ 0) :
    (1 - planarEdgeCross (x - p) (c - p) / planarEdgeCross (q - p) (c - p) -
        planarEdgeCross (q - p) (x - p) / planarEdgeCross (q - p) (c - p)) • p +
      (planarEdgeCross (x - p) (c - p) / planarEdgeCross (q - p) (c - p)) • q +
      (planarEdgeCross (q - p) (x - p) / planarEdgeCross (q - p) (c - p)) • c = x := by
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  rcases c with ⟨c₁,c₂⟩
  rcases x with ⟨x₁,x₂⟩
  generalize hd : planarEdgeCross ((q₁,q₂) - (p₁,p₂)) ((c₁,c₂) - (p₁,p₂)) = d at h ⊢
  apply Prod.ext <;>
    simp only [planarEdgeCross, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] <;>
    field_simp [h] <;> rw [← hd] <;>
    simp only [planarEdgeCross, Prod.mk_sub_mk] <;> ring

private theorem cross_bottom_mem (p q : Plane) (t : ℝ) :
    planarEdgeCross (q - p) (lineMap p q t - p) = 0 := by
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  simp only [lineMap_apply_module', planarEdgeCross, Prod.mk_sub_mk, Prod.mk_add_mk,
    Prod.smul_mk, smul_eq_mul]
  ring

/-- Two actual sides of a straight common edge induce opposite planar
orientations when both are initially parametrized with the same edge direction.
The test is at the midpoint of the common edge: a positive inward derivative
in core barycentric coordinates would enter the core triangle. -/
public theorem smooth_triangle_opposite_core_orientation
    {f : Plane → Plane} {p q c : Plane} {L : Plane →L[ℝ] Plane}
    (hF : HasFDerivAt f L ((1 / 2 : ℝ), 0))
    (hEdge : ∀ t ∈ I, f (t, 0) = lineMap p q t)
    (hCore : planarEdgeCross (q - p) (c - p) ≠ 0)
    (hBand : planarEdgeCross (L (1, 0)) (L (0, 1)) ≠ 0)
    (hInter : f '' Δ ∩ convexHull ℝ ({p, q, c} : Set Plane) = segment ℝ p q) :
    planarEdgeCross (L (1, 0)) (L (0, 1)) * planarEdgeCross (q - p) (c - p) < 0 := by
  let D := planarEdgeCross (q - p) (c - p)
  let x (s : ℝ) := f (1 / 2, s)
  let a (s : ℝ) := planarEdgeCross (x s - p) (c - p) / D
  let b (s : ℝ) := planarEdgeCross (q - p) (x s - p) / D
  have hL := chord_axis_derivative hF hEdge
  have hD : D ≠ 0 := hCore
  have hx₀ : x 0 = lineMap p q (1 / 2 : ℝ) := hEdge (1 / 2 : ℝ) (by norm_num)
  have hb₀ : b 0 = 0 := by
    change planarEdgeCross (q - p) (x 0 - p) / D = 0
    rw [hx₀, cross_bottom_mem, zero_div]
  have ha₀ : a 0 = 1 / 2 := by
    change planarEdgeCross (x 0 - p) (c - p) / D = 1 / 2
    rw [hx₀, div_eq_iff hD]
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    rcases c with ⟨c₁,c₂⟩
    simp only [D, lineMap_apply_module', planarEdgeCross, Prod.mk_sub_mk, Prod.mk_add_mk,
      Prod.smul_mk, smul_eq_mul]
    ring
  have hAxis : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ), t)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hx : HasDerivAt x (L (0, 1)) 0 := hF.comp_hasDerivAt 0 hAxis
  have hb : HasDerivAt b (planarEdgeCross (q - p) (L (0, 1)) / D) 0 := by
    unfold b planarEdgeCross
    have hX : HasDerivAt (fun s ↦ (x s).1) (L (0, 1)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hx
    have hY : HasDerivAt (fun s ↦ (x s).2) (L (0, 1)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hx
    have h₁ := (hY.sub_const p.2).const_mul (q - p).1
    have h₂ := (hX.sub_const p.1).const_mul (q - p).2
    exact (h₁.sub h₂).div_const D
  by_contra! hSign
  have hProd : 0 < planarEdgeCross (q - p) (L (0, 1)) * D := by
    rw [hL] at hBand hSign
    exact lt_of_le_of_ne hSign (Ne.symm (mul_ne_zero hBand hD))
  have hPos : 0 < deriv b 0 := by
    rw [hb.deriv]
    exact (div_pos_iff.mpr ((mul_pos_iff.mp hProd)))
  have ha : ContinuousAt a 0 := by
    unfold a planarEdgeCross
    have := hx.continuousAt
    fun_prop
  have hab : ContinuousAt (fun s ↦ a s + b s) 0 := ha.add hb.continuousAt
  have hEvA : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < a s :=
    (ha.eventually (eventually_gt_nhds (by rw [ha₀]; norm_num))).filter_mono nhdsWithin_le_nhds
  have hEvSum : ∀ᶠ s in 𝓝[>] (0 : ℝ), a s + b s < 1 :=
    (hab.eventually (eventually_lt_nhds (by simp only [ha₀, hb₀, add_zero]; norm_num))).filter_mono
      nhdsWithin_le_nhds
  have hEvB : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < b s := by
    filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos hPos hb₀).filter_mono
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0), self_mem_nhdsWithin] with s hs hs₀
    have hs₀' : 0 < s := hs₀
    rw [sub_zero, sign_pos hs₀'] at hs
    exact sign_eq_one_iff.mp hs
  have hSmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hAll : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < a s ∧ 0 < b s ∧ a s + b s < 1 ∧ 0 < s ∧ s < 1 / 2 := by
    filter_upwards [hEvA, hEvB, hEvSum, self_mem_nhdsWithin, hSmall]
      with s hs₁ hs₂ hs₃ hs₄ hs₅
    exact ⟨hs₁, hs₂, hs₃, hs₄, hs₅⟩
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄, hs₅⟩ := hAll.exists
  have hCoreMem : x s ∈ convexHull ℝ ({p, q, c} : Set Plane) := by
    have hp := subset_convexHull ℝ ({p, q, c} : Set Plane) (by simp : p ∈ ({p, q, c} : Set Plane))
    have hq := subset_convexHull ℝ ({p, q, c} : Set Plane) (by simp : q ∈ ({p, q, c} : Set Plane))
    have hc := subset_convexHull ℝ ({p, q, c} : Set Plane) (by simp : c ∈ ({p, q, c} : Set Plane))
    have hConv := convex_convexHull ℝ ({p, q, c} : Set Plane)
    have hWeights : ∑ i : Fin 3, (![1-a s-b s, a s, b s] : Fin 3 → ℝ) i = 1 := by
      rw [Fin.sum_univ_three]
      simp
      ring
    have hMem := hConv.sum_mem (t := Finset.univ) (w := ![1-a s-b s, a s, b s])
      (z := ![p,q,c]) (by intro i _; fin_cases i <;> simp <;> linarith) hWeights
      (by intro i _; fin_cases i <;> simpa)
    rw [Fin.sum_univ_three] at hMem
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hMem
    exact cross_ratio_coordinates p q c (x s) hD ▸ hMem
  have hBandMem : x s ∈ f '' Δ := by
    refine ⟨(1 / 2, s), ?_, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, hs₄.le, by linarith⟩
  have hSeg : x s ∈ segment ℝ p q := hInter ▸ ⟨hBandMem, hCoreMem⟩
  obtain ⟨t, _, ht⟩ := (segment_eq_image_lineMap ℝ p q).subset hSeg
  have hbZero : b s = 0 := by
    change planarEdgeCross (q - p) (x s - p) / D = 0
    rw [← ht, cross_bottom_mem, zero_div]
  exact hs₂.ne' hbZero

/-- For the actual periodic collar attached to a straight core complex,
every affine core face incident to a refined bottom chord has opposing
Jacobian sign in the original chord order. The intersection assumption
is the exact global core/wall identity, used through relative incidence. -/
public theorem periodicCollarChordBand_opposite_core_face_orientation
    (e : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q c : Plane)
    (hSource : MapsTo (lineMap p q) I e.source)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    [DecidableEq Plane] (K : SimplicialComplex ℝ Plane)
    (he : ({p,q} : Finset Plane) ∈ K.faces) (hf : ({p,q,c} : Finset Plane) ∈ K.faces)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    {L : Plane →L[ℝ] Plane}
    (hL : HasFDerivAt (periodicCollarChordBand e p q) L ((1 / 2 : ℝ), 0))
    (hD : planarEdgeCross (q - p) (c - p) ≠ 0)
    (hJ : planarEdgeCross (L (1, 0)) (L (0, 1)) ≠ 0) :
    planarEdgeCross (L (1, 0)) (L (0, 1)) * planarEdgeCross (q - p) (c - p) < 0 := by
  refine smooth_triangle_opposite_core_orientation hL ?_ hD hJ ?_
  · intro t ht
    simpa [periodicCollarChordBand] using e.left_inv (hSource ht)
  have hSub : ({p,q} : Finset Plane) ⊆ {p,q,c} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hEq := (periodicChordTriangles_inter_coreSimplex
    e g hR hTarget hNeg p q hSource hGraph K he hCore {p,q,c} hf).1
  simpa only [Finset.inter_eq_left.mpr hSub, Finset.coe_insert, Finset.coe_singleton,
    convexHull_pair] using hEq

/-- After orienting the lower collar face by the sign of its Jacobian,
the straight seam is traversed in the reverse parameter of the positively
ordered affine core face. In the negative collar case, swapping its two
coordinates moves the bottom side to the third standard coordinate edge. -/
public theorem periodicCollarChordBand_core_edge_reversal
    (e : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q c : Plane)
    (hSource : MapsTo (lineMap p q) I e.source)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    [DecidableEq Plane] (K : SimplicialComplex ℝ Plane)
    (he : ({p,q} : Finset Plane) ∈ K.faces) (hf : ({p,q,c} : Finset Plane) ∈ K.faces)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    {L : Plane →L[ℝ] Plane}
    (hL : HasFDerivAt (periodicCollarChordBand e p q) L ((1 / 2 : ℝ), 0))
    (hD : planarEdgeCross (q - p) (c - p) ≠ 0)
    (hJ : planarEdgeCross (L (1, 0)) (L (0, 1)) ≠ 0) :
    let D := planarEdgeCross (q - p) (c - p)
    let J := planarEdgeCross (L (1, 0)) (L (0, 1))
    let P := periodicCollarChordBand e p q
    let collarSide (t : ℝ) := if 0 < J then P (t,0) else P (Prod.swap (0,1-t))
    let coreSide (t : ℝ) := if 0 < D then lineMap p q t else lineMap q p t
    EqOn collarSide (fun t ↦ coreSide (1-t)) I := by
  intro D J P collarSide coreSide
  have hSign :=
    periodicCollarChordBand_opposite_core_face_orientation
      e g hR hTarget hNeg p q c hSource hGraph K he hf hCore hL hD hJ
  change J * D < 0 at hSign
  have hEdge (t : ℝ) (ht : t ∈ I) : P (t,0) = lineMap p q t := by
    simpa [P, periodicCollarChordBand] using e.left_inv (hSource ht)
  intro t ht
  change (if 0 < J then P (t,0) else P (1-t,0)) =
    (if 0 < D then lineMap p q (1-t) else lineMap q p (1-t))
  rcases mul_neg_iff.mp hSign with ⟨hPos, hNegD⟩ | ⟨hNegJ, hPos⟩
  · rw [ite_eq_left hPos, ite_eq_right hNegD.not_gt, hEdge t ht,
      lineMap_apply_one_sub]
  · rw [ite_eq_right hNegJ.not_gt, ite_eq_left hPos, hEdge _ (by constructor <;> linarith [ht.1, ht.2])]

private theorem cross_derivative_eq_det (L : Plane →L[ℝ] Plane) :
    planarEdgeCross (L (1,0)) (L (0,1)) = L.toLinearMap.det := by
  rw [← basis_det_finTwoProd_eq_planarEdgeCross]
  have hEq : (![L (1,0), L (0,1)] : Fin 2 → Plane) =
      L.toLinearMap ∘ (Module.Basis.finTwoProd ℝ) := by
    funext i
    fin_cases i <;> simp
  rw [hEq, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

private theorem cross_derivative_ne_zero
    (L : Plane →L[ℝ] Plane) (hL : Function.Injective L) :
    planarEdgeCross (L (1,0)) (L (0,1)) ≠ 0 := by
  rw [cross_derivative_eq_det, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]
  exact LinearMap.ker_eq_bot.mpr hL

/-- A positive core chart in its native mesh ordering and the lower
periodic band oriented in the same material plane have exactly reversed
parameters on their identified common edge. The two determinant signs
are recovered from the derivative rank and the positive mesh order. -/
public theorem periodicCollarChordBand_reverse_native_mesh_edge
    (e : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0) (p q : Plane)
    (hSource : MapsTo (lineMap p q) I e.source)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    [DecidableEq Plane] (K : SimplicialComplex ℝ Plane)
    (he : ({p,q} : Finset Plane) ∈ K.faces) {s : Finset Plane} (hf : s ∈ K.faces)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    (v : Fin 3 ≃ s)
    (hv : 0 < planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val))
    (i : Fin 3) (hEnds : ({p,q} : Finset Plane) = {(v i).val,(v (finRotate 3 i)).val})
    (hF : DifferentiableAt ℝ (periodicCollarChordBand e p q) ((1 / 2 : ℝ), 0))
    (hReg : Function.Injective (fderiv ℝ (periodicCollarChordBand e p q) ((1 / 2 : ℝ), 0))) :
    let F := periodicCollarChordBand e p q
    let L := fderiv ℝ F ((1 / 2 : ℝ), 0)
    let J := planarEdgeCross (L (1,0)) (L (0,1))
    let band := if 0 < J then F else F ∘ Prod.swap
    let j : Fin 3 := if 0 < J then 0 else 2
    EqOn (band ∘ coordinateTriangleEdge j)
      (fun t ↦ planarMeshTriangle (fun k ↦ (v k).val) (coordinateTriangleEdge i (1-t))) I := by
  intro F L J band j
  let a := (v i).val
  let b := (v (finRotate 3 i)).val
  let c := (v (finRotate 3 (finRotate 3 i))).val
  have hABC : ({a,b,c} : Finset Plane) = s := by
    have hVertices : s = ({(v 0).val,(v 1).val,(v 2).val} : Finset Plane) := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := v.surjective ⟨x,hx⟩
        have hVal : (v k).val = x := congrArg Subtype.val hk
        fin_cases k <;> simp [← hVal]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact (v _).property
    rw [hVertices]
    fin_cases i <;> ext x <;> simp [a,b,c,show finRotate 3 (0 : Fin 3) = 1 from rfl,
      show finRotate 3 (1 : Fin 3) = 2 from rfl, show finRotate 3 (2 : Fin 3) = 0 from rfl] <;> tauto
  have hABCpos : 0 < planarEdgeCross (b-a) (c-a) := by
    have hCycle (u v w : Plane) :
        planarEdgeCross (w-v) (u-v) = planarEdgeCross (v-u) (w-u) := by
      simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
      ring
    fin_cases i
    · exact hv
    · change 0 < planarEdgeCross ((v 2).val-(v 1).val) ((v 0).val-(v 1).val)
      rwa [hCycle]
    · change 0 < planarEdgeCross ((v 0).val-(v 2).val) ((v 1).val-(v 2).val)
      rwa [hCycle, hCycle]
  have hAB : a ≠ b := by
    intro hab
    simp [hab, planarEdgeCross] at hABCpos
  have hCases : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
    change ({p,q} : Finset Plane) = {a,b} at hEnds
    have hp : p = a ∨ p = b := by
      have h : p ∈ ({a,b} : Finset Plane) := hEnds ▸ Finset.mem_insert_self _ _
      simpa using h
    have hq : q = a ∨ q = b := by
      have h : q ∈ ({a,b} : Finset Plane) := hEnds ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simpa using h
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · have heq : b ∈ ({p,q} : Finset Plane) := hEnds.symm ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)
      simp [hp,hq,hAB.symm] at heq
    · exact Or.inl ⟨hp,hq⟩
    · exact Or.inr ⟨hp,hq⟩
    · have heq : a ∈ ({p,q} : Finset Plane) := hEnds.symm ▸ Finset.mem_insert_self _ _
      simp [hp,hq,hAB] at heq
  have hSwap (u v w : Plane) :
      planarEdgeCross (u-v) (w-v) = -planarEdgeCross (v-u) (w-u) := by
    simp only [planarEdgeCross, Prod.fst_sub, Prod.snd_sub]
    ring
  have hpqc : ({p,q,c} : Finset Plane) = s := by
    rw [← hABC]
    rcases hCases with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [hp,hq]
    · rw [hp,hq, Finset.insert_comm]
  have hCoreNonzero : planarEdgeCross (q-p) (c-p) ≠ 0 := by
    rcases hCases with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · simpa only [hp,hq] using hABCpos.ne'
    · rw [hp,hq,hSwap]
      exact neg_ne_zero.mpr hABCpos.ne'
  have hReversal :=
    periodicCollarChordBand_core_edge_reversal e g hR hTarget hNeg p q c hSource hGraph
      K he (hpqc.symm ▸ hf) hCore hF.hasFDerivAt hCoreNonzero (cross_derivative_ne_zero L hReg)
  intro t ht
  change (if 0 < J then F else F ∘ Prod.swap)
      (coordinateTriangleEdge (if 0 < J then 0 else 2) t) =
    planarMeshTriangle (fun k ↦ (v k).val) (coordinateTriangleEdge i (1-t))
  have hB : (if 0 < J then F else F ∘ Prod.swap)
      (coordinateTriangleEdge (if 0 < J then 0 else 2) t) =
      (if 0 < J then F (t,0) else F (Prod.swap (0,1-t))) := by
    by_cases hj : 0 < J <;> simp [hj,coordinateTriangleEdge]
  rw [hB, planarMeshTriangle_coordinateTriangleEdge]
  have hRight : (if 0 < planarEdgeCross (q-p) (c-p) then lineMap p q (1-t)
      else lineMap q p (1-t)) = lineMap a b (1-t) := by
    rcases hCases with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · rw [hp,hq, ite_eq_left hABCpos]
    · have hn : ¬ 0 < planarEdgeCross (a-b) (c-b) := by
        rw [hSwap]
        linarith
      rw [hp,hq, ite_eq_right hn]
  exact (hReversal ht).trans hRight

/-- The fixed orientation of the entire collar gives the correct
positive traversal at each true core seam. The sign used by its
native mesh face is matched by the physical side of the collar,
including for a collar whose original angular order is negative. -/
public theorem oriented_periodicCollarChordBand_reverse_native_mesh_edge
    (e : OpenPartialHomeomorph Plane (Circle₁ × ℝ)) (g : Circle₁ → ℝ)
    {R : ℝ} (hR : 0 < R)
    (hTarget : (univ : Set Circle₁) ×ˢ Ioo (-R) R ⊆ e.target)
    (hNeg : ∀ θ, g θ ∈ Ioo (-R) 0)
    (hAngle : ContDiffOn ℝ 1
      (fun x ↦ (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero) (e x).1 : ℂ))
      e.source)
    (hHeight : ContDiffOn ℝ 1 (fun x ↦ (e x).2) e.source)
    (hInverse : ContDiffOn ℝ 1 (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2))
      {z : Plane | ((z.1 : Circle₁),z.2) ∈ e.target})
    (a : ℝ) (p q : Plane)
    (hChord : MapsTo (lineMap p q) I (realPeriodicCollar e a).source)
    (hLong : ∀ t ∈ I, 0 < deriv (fun u ↦ (realPeriodicCollar e a (lineMap p q u)).1) t)
    (hChordHeight : ∀ t ∈ I, (realPeriodicCollar e a (lineMap p q t)).2 < 0)
    (hFiber : ∀ t ∈ I, {(realPeriodicCollar e a (lineMap p q t)).1} ×ˢ
      Icc (realPeriodicCollar e a (lineMap p q t)).2 0 ⊆ (realPeriodicCollar e a).target)
    (hGraph : ∀ t ∈ I, (e (lineMap p q t)).2 = g (e (lineMap p q t)).1)
    [DecidableEq Plane] (K : SimplicialComplex ℝ Plane)
    (he : ({p,q} : Finset Plane) ∈ K.faces) {s : Finset Plane} (hf : s ∈ K.faces)
    (hCore : K.space ∩ collarGraphStrip e g = range (fun θ ↦ e.symm (θ,g θ)))
    (v : Fin 3 ≃ s)
    (hv : 0 < planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val))
    (i : Fin 3) (hEnds : ({p,q} : Finset Plane) = {(v i).val,(v (finRotate 3 i)).val}) :
    let o := ContinuousLinearEquiv.refl ℝ Plane
    let F := periodicCollarChordBand e p q
    let j := (periodicCollarOrientationSidePerm o e).symm 0
    EqOn (orientPeriodicCollarChart o e F ∘ coordinateTriangleEdge j)
      (fun t ↦ planarMeshTriangle (fun k ↦ (v k).val) (coordinateTriangleEdge i (1-t))) I := by
  intro o F j
  let J₀ := orientedPlaneJacobian o (fun z : Plane ↦ e.symm ((z.1 : Circle₁),z.2)) 0
  have hZero (θ : Circle₁) : (θ, (0 : ℝ)) ∈ e.target :=
    hTarget ⟨mem_univ θ, neg_lt_zero.mpr hR, hR⟩
  let m : Plane := (1 / 2, 0)
  have hm : m ∈ I ×ˢ I := ⟨by norm_num, by norm_num⟩
  have hSign := periodicCollarChordBand_jacobian_pos_iff_inverse_zero o e hZero
    hAngle hHeight hInverse a p q hChord hLong hChordHeight hFiber hm
  have hoF : (o ∘ F) = F := rfl
  have hDet : orientedPlaneJacobian o F m = (fderiv ℝ F m).toLinearMap.det := by
    rw [orientedPlaneJacobian, hoF]
  have hNZ : (fderiv ℝ F m).toLinearMap.det ≠ 0 := hDet ▸ hSign.1
  have hF : DifferentiableAt ℝ F m := by
    by_contra hf
    rw [fderiv_zero_of_not_differentiableAt hf] at hNZ
    exact hNZ (by simp)
  have hReg : Function.Injective (fderiv ℝ F m) := by
    have hd := hNZ
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not] at hd
    exact LinearMap.ker_eq_bot.mp hd
  have hSource : MapsTo (lineMap p q) I e.source := by
    intro t ht
    let d := realPeriodicCollar e a
    let w := d (lineMap p q t)
    have hw : w ∈ d.target := d.map_source (hChord ht)
    have heT := ((realPeriodicCollar_mem_target_iff e a w).mp hw).2
    have heS := e.symm.map_source heT
    rw [← realPeriodicCollar_symm_apply e a w, d.left_inv (hChord ht)] at heS
    exact heS
  have hNative := periodicCollarChordBand_reverse_native_mesh_edge e g hR hTarget
    hNeg p q hSource hGraph K he hf hCore v hv i hEnds hF hReg
  have hPositive : (0 < planarEdgeCross (fderiv ℝ F m (1,0)) (fderiv ℝ F m (0,1))) ↔
      0 < J₀ := by
    rw [cross_derivative_eq_det, ← hDet]
    exact hSign.2
  have hj : j = (if 0 < J₀ then 0 else 2) := by
    dsimp [j, periodicCollarOrientationSidePerm, J₀]
    split <;> simp
  change EqOn ((if 0 < J₀ then F else F ∘ Prod.swap) ∘ coordinateTriangleEdge j) _ I
  rw [hj]
  simp only [← hPositive]
  exact hNative

end LeanGeometry.Ilmanen1995
