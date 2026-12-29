module

public import LeanGeometry.Geometry.Kahler.HolomorphicProduct
public import LeanGeometry.Geometry.Kahler.HorizontalZeroFiber
public import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrdered
import LeanGeometry.Geometry.Kahler.HorizontalTranslationOrderedMetric
import LeanGeometry.Geometry.Kahler.HorizontalBackwardSubmersion

/-! # A global holomorphic product from orthonormal parallel coordinates

Translate a point back by its own coordinates to obtain the second
projection. Its derivative is an isometric transport of the vertical
projection. The factor carries the metric induced on the zero fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter IsManifold
open scoped Manifold ContDiff Topology

local notation "V(" n ")" => (Fin n → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
variable {n d m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] {w : ↥(closedForms n X)}

private theorem projection_chart {Z : X → V(d)}
    [ChartedSpace V(m) N(Z)] {P : V(n) ≃L[ℂ] (V(d) × V(m))}
    {b : ↥(closedForms m N(Z))} (g : Chart m N(Z))
    {A : OpenPartialHomeomorph X V(n)} (hA : IsFiberSlice Z 0 P A g.val)
    (q : Chart n X) (p : V(n) → N(Z)) {z : V(n)} (hc : ContinuousAt p z)
    (hg : p z ∈ g.val.source) (hq : (p z).val ∈ q.val.source)
    (hd : ContDiffAt ℂ ω (q.val ∘ Subtype.val ∘ p) z)
    (hpair : ∀ v, v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
      ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
        ![fderiv ℂ (fun a ↦ q.val (g.val.symm a).val) v u,
          fderiv ℂ (fun a ↦ q.val (g.val.symm a).val) v t]) :
    let F := q.val ∘ Subtype.val ∘ p
    let H := g.val ∘ p
    ContDiffAt ℂ ω H z ∧ ∀ u v,
      b.val g (H z) ![fderiv ℂ H z u, fderiv ℂ H z v] =
        w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] := by
  intro F H
  have ha := (hA.2.2.1 _).mp hg
  have hc' := continuous_subtype_val.continuousAt.comp hc
  have had : ContDiffAt ℂ ω (A ∘ Subtype.val ∘ p) z := by
    have ht := analytic_maximal_transition (subset_maximalAtlas q.property) hA.1 hq ha
    apply (ht.comp z hd).congr_of_eventuallyEq
    filter_upwards [hc'.eventually (q.val.open_source.eventually_mem hq)] with a h
    exact congrArg A (q.val.left_inv h).symm
  have hH : ContDiffAt ℂ ω H z := zero_fiber_chart_comp_contDiffAt hA hg hc had
  have hv : H z ∈ g.val.target := g.val.map_source hg
  have he : g.val.symm (H z) = p z := g.val.left_inv hg
  have hq' : (g.val.symm (H z)).val ∈ q.val.source := by rwa [he]
  let J := fun t ↦ q.val (g.val.symm t).val
  have hj : ContDiffAt ℂ ω J (H z) := (fiber_inclusion_chart A g.val hA q hv hq').1
  have hnear : F =ᶠ[𝓝 z] J ∘ H := by
    filter_upwards [hc.eventually (g.val.open_source.eventually_mem hg)] with a h
    exact congrArg (q.val ∘ Subtype.val) (g.val.left_inv h).symm
  refine ⟨hH, fun u v ↦ ?_⟩
  rw [hpair _ hv hq', he, hnear.fderiv_eq, fderiv_comp _ (hj.differentiableAt (by simp))
    (hH.differentiableAt (by simp))]
  rfl

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- Parallel orthonormal coordinate gradients on a complete shrinker
split off a Euclidean factor with the given first projection. The
zero slice is the original inclusion of the fiber. -/
theorem IsKahlerRicciShrinker.exists_holomorphic_product_of_coordinates [Nonempty X]
    (hs : IsKahlerRicciShrinker w f a) (s r : Fin d → FunR) (Z : X → V(d))
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hs.positive.chartGradient (r i) e z = I • hs.positive.chartGradient (s i) e z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) :
    ∃ c : ChartedSpace V(n - d) N(Z), letI := c
      IsManifold 𝓘(ℂ, V(n - d)) ω N(Z) ∧
      ∃ (b : ↥(closedForms (n - d) N(Z))) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
        (φ : X ≃ₜ V(d) × N(Z)), IsPositiveForm b ∧ IsHolomorphicProduct w b σ φ ∧
          (∀ x, (φ x).1 = Z x) ∧
          ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d)))
            (A : Chart (n - d) N(Z) → OpenPartialHomeomorph X V(n)),
            (∀ g, IsFiberSlice Z 0 P (A g) g.val) ∧
            (∀ (g : Chart (n - d) N(Z)) (q : Chart n X) (v : V(n - d)),
              v ∈ g.val.target → (g.val.symm v).val ∈ q.val.source →
              ∀ u t, b.val g v ![u,t] = w.val q (q.val (g.val.symm v).val)
                ![fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v u,
                  fderiv ℂ (fun y ↦ q.val (g.val.symm y).val) v t]) ∧
            ∀ y : N(Z), φ.symm (0,y) = y.val := by
  obtain ⟨A,B,hA,hB,hAB,hBA,hZA,hZB,_,hJ,h0⟩ :=
    hs.positive.exists_ordered_translations hs.complete s r Z hZ hI hpar hrot hss hrr hsr
  obtain ⟨hM,hsub⟩ := holomorphic_submersion_of_coordinate_gradients hs.positive s Z hhol hdZ
  let R : X → N(Z) := fun x ↦ ⟨B (Z x) x, (hZB _ _).trans (sub_self _)⟩
  have hR : Continuous R :=
    (hB.comp (hM.continuous.prodMk continuous_id)).subtype_mk _
  let φ : X ≃ₜ V(d) × N(Z) := {
    toFun := fun x ↦ (Z x,R x)
    invFun := fun y ↦ A y.1 y.2.val
    left_inv := fun x ↦ hAB _ _
    right_inv := by
      rintro ⟨u,y⟩
      have he : Z (A u y.val) = u := by rw [hZA, y.property, zero_add]
      refine Prod.ext he (Subtype.ext ?_)
      change B (Z (A u y.val)) (A u y.val) = y.val
      rw [he,hBA]
    continuous_toFun := hM.continuous.prodMk hR
    continuous_invFun := hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) }
  have hzero : 0 ∈ Set.range Z := (R (Classical.arbitrary X)).property ▸
    Set.mem_range_self (f := Z) (R (Classical.arbitrary X)).val
  obtain ⟨c,P,hm,_,Q,hQ,b,hb,hpair⟩ := exists_shrinker_zero_fiber hs hM hsub hzero
  let _ : ChartedSpace V(n - d) N(Z) := c
  have hdim := P.toLinearEquiv.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at hdim
  let σ := (finCongr hdim).trans finSumFinEquiv.symm
  refine ⟨c,hm,b,σ,φ,hb,?_,fun _ ↦ rfl,P,Q,hQ,hpair,fun y ↦ h0 y.val⟩
  apply isHolomorphicProduct_of_vertical_pairing hs.positive s σ φ
  · intro x i
    change (Z x i).re = _
    rw [hZ, add_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, add_zero]
  intro e g z hz hg
  let L := Z ∘ e.val.symm
  let p := R ∘ e.val.symm
  let q := achart V(n) (p z).val
  have hq : (p z).val ∈ q.val.source := mem_chart_source _ _
  let F := fun y : V(d) × V(n) ↦ q.val (B y.1 (e.val.symm y.2))
  let H := q.val ∘ Subtype.val ∘ p
  have hL : ContDiffAt ℂ ω L z := hhol e z hz
  obtain ⟨hF,D,hi,hD⟩ := hJ (L z) e q z hz hq
  have hH : ContDiffAt ℂ ω H z := hF.comp z (f := fun y ↦ (L y,y)) (hL.prodMk contDiffAt_id)
  obtain ⟨hp,he⟩ := projection_chart (w := w) (b := b) g (hQ g) q p
    (hR.continuousAt.comp (e.val.continuousAt_symm hz)) hg hq hH (hpair g q)
  have hd (v : V(n)) : fderiv ℂ H z v =
      D (v - ∑ i, fderiv ℂ L z v i • hs.positive.chartGradient (s i) e z) := by
    have h := (hF.differentiableAt (by simp)).hasFDerivAt.comp z (f := fun y ↦ (L y,y))
      ((hL.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id z))
    exact (DFunLike.congr_fun h.fderiv v).trans (hD _ _)
  refine ⟨hL,hp,fun i ↦ hdZ i e z hz,fun u v ↦ (he u v).trans ?_⟩
  rw [hd,hd]
  exact hi _ _

end LeanGeometry.Kahler
