module

public import LeanGeometry.Geometry.Kahler.PrimitiveAtlasVolume
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Vertical densities in holomorphic trivializations

Use a fixed splitting of the ambient coordinate space. A change of chart
on the model fiber acts on the ambient coordinates by conjugating the
identity times the change of fiber coordinates through this splitting.
Its determinant is the ordinary complex fiber Jacobian.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Function IsManifold Set
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n d r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(r) N]

variable (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : OpenPartialHomeomorph (V(d) × N) X)
    (e : Chart r N)

/-- The ambient chart obtained from a chart on the model fiber and a local
trivialization from the product to the total space. -/
@[expose] noncomputable def directFamilyChart : OpenPartialHomeomorph X V(n) :=
  T.symm.trans (((OpenPartialHomeomorph.refl V(d)).prod e.val).trans
    P.symm.toHomeomorph.toOpenPartialHomeomorph)

/-- The points where the trivialization and fiber chart both apply. -/
theorem mem_directFamilyChart_source {x : X} :
    x ∈ (directFamilyChart P T e).source ↔ x ∈ T.target ∧ (T.symm x).2 ∈ e.val.source := by
  exact ⟨fun h ↦ ⟨h.1,h.2.1.2⟩,fun h ↦ ⟨h.1,⟨trivial,h.2⟩,trivial⟩⟩

/-- The target in split coordinates. -/
theorem mem_directFamilyChart_target {z : V(n)} :
    z ∈ (directFamilyChart P T e).target ↔
      (P z).2 ∈ e.val.target ∧ ((P z).1, e.val.symm (P z).2) ∈ T.source :=
  ⟨fun h ↦ ⟨h.1.2.2,h.2⟩,fun h ↦ ⟨⟨trivial,trivial,h.1⟩,h.2⟩⟩

/-- The ambient chart in the fixed splitting. -/
theorem directFamilyChart_apply (x : X) :
    directFamilyChart P T e x = P.symm ((T.symm x).1,e.val (T.symm x).2) := rfl

/-- The inverse ambient chart in the fixed splitting. -/
theorem directFamilyChart_symm_apply (z : V(n)) :
    (directFamilyChart P T e).symm z = T ((P z).1,e.val.symm (P z).2) := rfl

variable [ChartedSpace V(n) X] [IsManifold I(n) ω X] [IsManifold I(r) ω N]

/-- Product coordinates through a biholomorphic trivialization belong to
the maximal holomorphic atlas. -/
theorem directFamilyChart_mem_maximalAtlas
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target) :
    directFamilyChart P T e ∈ maximalAtlas I(n) ω X := by
  have he := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    obtain ⟨ht,hv⟩ := (mem_directFamilyChart_source P T e).mp hx
    have ha := hR.contMDiffAt (T.open_target.mem_nhds ht)
    have hb := (contMDiffAt_of_mem_maximalAtlas he hv).comp x ha.snd
    exact ((P.symm.contDiff.contDiffAt.contMDiffAt).comp x
      (ha.fst.prodMk_space hb)).contMDiffWithinAt
  · intro z hz
    obtain ⟨hv,ht⟩ := (mem_directFamilyChart_target P T e).mp hz
    have ha := hT.contMDiffAt (T.open_source.mem_nhds ht)
    have hp : ContDiffAt ℂ ω P z := P.contDiff.contDiffAt
    have hb := (contMDiffAt_symm_of_mem_maximalAtlas he hv).comp z hp.snd.contMDiffAt
    exact (ha.comp z (hp.fst.contMDiffAt.prodMk hb)).contMDiffWithinAt
variable (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    {y : V(d)} (hy : ∀ x, (y,x) ∈ T.source)

omit [ChartedSpace V(n) X] [IsManifold I(n) ω X] in
/-- Along a fiber of a holomorphic family, the ambient canonical
transition in product coordinates is exactly the vertical Jacobian. -/
theorem canonicalTransition_directFamilyChart (g : Chart r N) {v : V(r)}
    (hv : v ∈ e.val.target) (hg : e.val.symm v ∈ g.val.source)
    (ht : (y,e.val.symm v) ∈ T.source) :
    canonicalTransition (directFamilyChart P T e) (directFamilyChart P T g)
      (T (y,e.val.symm v)) = chartJac e g v := by
  let L := g.val ∘ e.val.symm
  have hd : DifferentiableAt ℂ L v := (chart_change_contDiffAt e g hv hg).differentiableAt (by simp)
  let G := Prod.map (id : V(d) → V(d)) L
  let a := directFamilyChart P T e
  let b := directFamilyChart P T g
  have ha : a (T (y,e.val.symm v)) = P.symm (y,v) := by
    rw [directFamilyChart_apply, T.left_inv ht, e.val.right_inv hv]
  have he : b ∘ a.symm =ᶠ[𝓝 (P.symm (y,v))] P.symm ∘ G ∘ P := by
    have hu : P.symm (y,v) ∈ a.target := by
      rw [mem_directFamilyChart_target, P.apply_symm_apply]
      exact ⟨hv,ht⟩
    filter_upwards [a.open_target.eventually_mem hu] with z hz
    have hz' := ((mem_directFamilyChart_target P T e).mp hz).2
    simp only [Function.comp_apply, a, b, directFamilyChart_apply, directFamilyChart_symm_apply,
      T.left_inv hz']
    rfl
  have hG := HasFDerivAt.prodMap (y,v) (hasFDerivAt_id (𝕜 := ℂ) y) hd.hasFDerivAt
  have hp := P.hasFDerivAt (x := P.symm (y,v))
  have hG' := (P.symm.hasFDerivAt.comp (y,v) hG)
  rw [← P.apply_symm_apply (y,v)] at hG'
  have h := (hG'.comp _ hp).congr_of_eventuallyEq he
  change LinearMap.det (fderiv ℂ (b ∘ a.symm) (a (T (y,e.val.symm v)))).toLinearMap = _
  rw [ha, h.fderiv, chartJac, LinearMap.det_toMatrix']
  let D := (fderiv ℂ L v).toLinearMap
  exact (LinearMap.det_conj (LinearMap.prodMap (LinearMap.id : V(d) →ₗ[ℂ] V(d)) D)
    P.symm.toLinearEquiv).trans ((LinearMap.det_prodMap _ _).trans (by rw [LinearMap.det_id,one_mul]))


variable (Θ : PositiveVolume n X)

omit [ChartedSpace V(n) X] [IsManifold I(n) ω X] [IsManifold I(r) ω N] in
include hy in
private theorem chart_mem {x : N} (hx : x ∈ e.val.source) :
    T (y,x) ∈ (directFamilyChart P T e).source := by
  rw [mem_directFamilyChart_source, T.left_inv (hy x)]
  exact ⟨T.map_source (hy x),hx⟩

include hy hT hR in
private theorem density_smooth {v : V(r)} (hv : v ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun z ↦ Θ.atlasDensity (directFamilyChart P T e)
      (T (y,e.val.symm z))) v := by
  let a := directFamilyChart P T e
  let j := fun z ↦ T (y,e.val.symm z)
  have ha := directFamilyChart_mem_maximalAtlas P T e hT hR
  have hx : j v ∈ a.source := chart_mem P T e hy (e.val.map_target hv)
  have hj : ContMDiffAt I(r) I(n) ω j v :=
    (hT.contMDiffAt (T.open_source.mem_nhds (hy _))).comp v
      (contMDiffAt_const.prodMk (contMDiffAt_symm_of_mem_maximalAtlas
        (subset_maximalAtlas e.property) hv))
  let q := achart V(n) (j v)
  have hq : j v ∈ q.val.source := mem_chart_source _ _
  have hd : ContDiffAt ℂ ω (a ∘ j) v :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas ha hx).comp v hj)
  obtain ⟨b,hb,hb₀,hg⟩ := Θ.atlasDensity_germ ha hj.continuousAt hx q hq hd
  have hs : ContDiffAt ℂ ω (q.val ∘ j) v :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
      (subset_maximalAtlas q.property) hq).comp v hj)
  have hn : ContDiffAt ℝ ∞ (fun z ↦ Complex.normSq (b z)) v := by
    apply (contDiffAt_log_normSq hb hb₀).exp.congr_of_eventuallyEq
    filter_upwards [hb.continuousAt.eventually_ne hb₀] with z hz
    exact (Real.exp_log (Complex.normSq_pos.mpr hz)).symm
  exact (hn.mul ((Θ.smooth q _ (q.val.map_source hq)).comp v
    ((hs.of_le (m := ∞) (by simp)).restrict_scalars ℝ))).congr_of_eventuallyEq hg

/-- Pull the ambient density back to the fixed fiber in a holomorphic
trivialization. Only the entire fiber at the given parameter must lie
in the domain of the trivialization. -/
@[expose] noncomputable def directFiberVolume (P : V(n) ≃L[ℂ] (V(d) × V(r)))
    (T : OpenPartialHomeomorph (V(d) × N) X)
    (hT : ContMDiffOn (I(d).prod I(r)) I(n) ω T T.source)
    (hR : ContMDiffOn I(n) (I(d).prod I(r)) ω T.symm T.target)
    (Θ : PositiveVolume n X) (y : V(d)) (hy : ∀ x, (y,x) ∈ T.source) : PositiveVolume r N := by
  classical
  let a := directFamilyChart P T
  have ha (e : Chart r N) := directFamilyChart_mem_maximalAtlas P T e hT hR
  exact {
    density e v := if v ∈ e.val.target then Θ.atlasDensity (a e) (T (y,e.val.symm v)) else 0
    off e v hv := ite_eq_right hv
    positive e v hv := by
      rw [ite_eq_left hv]
      exact Θ.atlasDensity_pos (ha e) (chart_mem P T e hy (e.val.map_target hv))
    smooth e v hv := by
      apply (density_smooth P T e hT hR hy Θ hv).congr_of_eventuallyEq
      filter_upwards [e.val.open_target.eventually_mem hv] with z hz
      exact ite_eq_left hz
    change e g v hv hg := by
      rw [ite_eq_left hv,ite_eq_left (g.val.map_source hg),g.val.left_inv hg]
      rw [Θ.atlasDensity_change (ha e) (ha g) (chart_mem P T e hy (e.val.map_target hv))
        (chart_mem P T g hy hg)]
      exact congrArg (fun c ↦ Complex.normSq c * Θ.atlasDensity (a g) (T (y,e.val.symm v)))
        (canonicalTransition_directFamilyChart P T e g hv hg (hy _))
  }

/-- Fiber coefficient in the associated ambient chart. -/
theorem directFiberVolume_density {v : V(r)} (hv : v ∈ e.val.target) :
    (directFiberVolume P T hT hR Θ y hy).density e v =
      Θ.atlasDensity (directFamilyChart P T e) (T (y,e.val.symm v)) := by
  simp only [directFiberVolume, ite_eq_left hv]

/-- In an arbitrary ambient chart the coefficient is the ambient density
times the squared modulus of the holomorphic Jacobian of the full
coordinate map, with the base directions included. -/
theorem directFiberVolume_density_chart {v : V(r)} (hv : v ∈ e.val.target)
    (q : Chart n X) (hq : T (y,e.val.symm v) ∈ q.val.source) :
    let F := fun p : V(d) × V(r) ↦ q.val (T (p.1,e.val.symm p.2))
    ContDiffAt ℂ ω F (y,v) ∧
      (directFiberVolume P T hT hR Θ y hy).density e v =
        Complex.normSq (fderiv ℂ (F ∘ P) (P.symm (y,v))).toLinearMap.det *
          Θ.density q (F (y,v)) := by
  intro F
  let a := directFamilyChart P T e
  have ha := directFamilyChart_mem_maximalAtlas P T e hT hR
  have hx := chart_mem P T e hy (e.val.map_target hv)
  have he : a (T (y,e.val.symm v)) = P.symm (y,v) := by
    rw [directFamilyChart_apply, T.left_inv (hy _), e.val.right_inv hv]
  constructor
  · have hd : ContDiffAt ℂ ω (F ∘ P) (P.symm (y,v)) := by
      rw [← he]
      exact analytic_maximal_transition ha (subset_maximalAtlas q.property) hx hq
    have hb : (F ∘ P) ∘ P.symm = F := by
      funext t
      simp only [Function.comp_apply, P.apply_symm_apply]
    rw [← hb]
    exact hd.comp _ P.symm.contDiff.contDiffAt
  · rw [directFiberVolume_density P T e hT hR hy Θ hv, Θ.atlasDensity_eq ha hx q hq, ← he]
    rfl

end LeanGeometry.Kahler
