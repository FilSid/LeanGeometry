module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Restriction of holomorphic isometries to the zero fiber

Compare the two compositions in the square formed by the ambient map,
the restricted map and the inclusion. Differentiating gives the pairing
identity in arbitrary charts on the fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter IsManifold
open scoped Manifold ContDiff Topology

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n m d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}
    {Z : X → V(d)} [ChartedSpace V(m) N(Z)] [IsManifold 𝓘(ℂ, V(m)) ω N(Z)]
    {P : V(n) ≃L[ℂ] (V(d) × V(m))} {b : ↥(closedForms m N(Z))}

/-- A holomorphic map on the zero fiber induced by an ambient
holomorphic isometry preserves the induced form. -/
theorem isometry_zero_fiber_of_isometry
    (A : Chart m N(Z) → OpenPartialHomeomorph X V(n))
    (hA : ∀ g, IsFiberSlice Z 0 P (A g) g.val)
    (hpair : ∀ (g : Chart m N(Z)) (q : Chart n X) (v : V(m)),
      v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
      ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
        ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
          fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t])
    (D : X → X) (E : N(Z) → N(Z)) (hDE : ∀ x, (E x).val = D x.val)
    (hE : ContMDiff 𝓘(ℂ, V(m)) 𝓘(ℂ, V(m)) ω E)
    (hD : ∀ (e q : Chart n X) z, z ∈ e.val.target → D (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ D ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, w.val e z ![u,v] =
        w.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v]) :
    ∀ (e q : Chart m N(Z)) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, b.val e z ![u,v] =
        b.val q (F z) ![fderiv ℂ F z u,fderiv ℂ F z v] := by
  intro e q z hz hq F
  have hF : ContDiffAt ℂ ω F z := by
    have he := subset_maximalAtlas (I := 𝓘(ℂ, V(m))) (n := ω) e.property
    have ha := subset_maximalAtlas (I := 𝓘(ℂ, V(m))) (n := ω) q.property
    exact contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas ha hq).comp z
      ((hE _).comp z (contMDiffAt_symm_of_mem_maximalAtlas he hz)))
  let a := achart V(n) (e.val.symm z).val
  let c := achart V(n) (E (e.val.symm z)).val
  let J := fun y ↦ a.val (e.val.symm y).val
  let K := fun y ↦ c.val (q.val.symm y).val
  let G := c.val ∘ D ∘ a.val.symm
  have ha : (e.val.symm z).val ∈ a.val.source := mem_chart_source _ _
  have hc : (E (e.val.symm z)).val ∈ c.val.source := mem_chart_source _ _
  have hv : F z ∈ q.val.target := q.val.map_source hq
  have hq' : q.val.symm (F z) = E (e.val.symm z) := q.val.left_inv hq
  have hc' : (q.val.symm (F z)).val ∈ c.val.source := by rwa [hq']
  have hj : ContDiffAt ℂ ω J z := (fiber_inclusion_chart _ _ (hA e) a hz ha).1
  have hk : ContDiffAt ℂ ω K (F z) := (fiber_inclusion_chart _ _ (hA q) c hv hc').1
  have he : a.val.symm (J z) = (e.val.symm z).val := a.val.left_inv ha
  have hg : D (a.val.symm (J z)) ∈ c.val.source := by rwa [he, ← hDE]
  obtain ⟨hG,hi⟩ := hD a c (J z) (a.val.map_source ha) hg
  have hnear : G ∘ J =ᶠ[𝓝 z] K ∘ F := by
    have h := e.val.continuousAt_symm hz
    filter_upwards [(continuous_subtype_val.continuousAt.comp h).eventually
      (a.val.open_source.eventually_mem ha), (hE.continuous.continuousAt.comp h).eventually
        (q.val.open_source.eventually_mem hq)] with y hy hy'
    simp only [Function.comp_apply] at hy hy'
    simp only [Function.comp_apply, G, J, K, F, a.val.left_inv hy, q.val.left_inv hy', hDE]
  have hder := hnear.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z (show DifferentiableAt ℂ G (J z) from hG.differentiableAt (by simp))
    (hj.differentiableAt (by simp)), fderiv_comp z (hk.differentiableAt (by simp))
    (hF.differentiableAt (by simp))] at hder
  refine ⟨hF, fun u v ↦ ?_⟩
  refine (hpair e a z hz ha u v).trans ((hi (fderiv ℂ J z u) (fderiv ℂ J z v)).trans ?_)
  change w.val c (G (J z)) ![fderiv ℂ G (J z) (fderiv ℂ J z u),
      fderiv ℂ G (J z) (fderiv ℂ J z v)] = _
  have hd (x) : fderiv ℂ G (J z) (fderiv ℂ J z x) =
      fderiv ℂ K (F z) (fderiv ℂ F z x) := DFunLike.congr_fun hder x
  rw [hd, hd, hpair q c _ hv hc']
  exact congrArg (fun y ↦ w.val c y ![fderiv ℂ K (F z) (fderiv ℂ F z u),
    fderiv ℂ K (F z) (fderiv ℂ F z v)]) hnear.eq_of_nhds

end LeanGeometry.Kahler
