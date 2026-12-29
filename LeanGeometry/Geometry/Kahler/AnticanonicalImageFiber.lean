module

public import LeanGeometry.Geometry.Kahler.AnticanonicalImage
import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensityAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The base anticanonical line and the direct image on an actual fiber

Adapted charts through a given point may use different coordinates on
the base. The ambient determinant is the product of the base and fiber
determinants. This identifies the local generators of the direct image
with the base multivectors, even without a holomorphic trivialization
of the family.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Function Filter IsManifold Module
open scoped ContDiff Manifold TensorProduct Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "Fib(" f "," y ")" => {p // f p = y}
variable {n r d : ℕ}

private theorem det_fiber_blocks (L : (V(d) × V(r)) →ₗ[ℂ] (V(d) × V(r)))
    (B : V(d) →ₗ[ℂ] V(d)) (D : V(r) →ₗ[ℂ] V(r))
    (hb : ∀ w, (L w).1 = B w.1) (hd : ∀ z, (L (0,z)).2 = D z) :
    L.det = B.det * D.det := by
  let b := Pi.basisFun ℂ (Fin d)
  let c := Pi.basisFun ℂ (Fin r)
  let C := Matrix.of fun i j ↦ (L (b j, 0)).2 i
  have he : LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b B) 0 C (LinearMap.toMatrix c c D) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [LinearMap.toMatrix_apply, Basis.prod_apply, hb, hd, C, b, c]
  rw [← LinearMap.det_toMatrix (b.prod c), he, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace V(n) X] [ChartedSpace V(d) Y] {f : X → Y} {y : Y}
    {P : V(n) ≃L[ℂ] (V(d) × V(r))}
    {a b : OpenPartialHomeomorph X V(n)} {u v : OpenPartialHomeomorph Fib(f,y) V(r)}
    {c : OpenPartialHomeomorph Y V(d)} {p : Fib(f,y)}

/-- The determinant of the change to an adapted chart using an arbitrary
base frame. The new chart need only be adapted as a germ at the point. -/
theorem canonicalTransition_fiber_base (h : IsFiberSlice f y P a u)
    (hb : b ∈ maximalAtlas I(n) ω X) (hc : c ∈ maximalAtlas I(d) ω Y)
    (hc₀ : y ∈ c.source) (hp : p ∈ u.source) (hb₀ : p.val ∈ b.source)
    (hbase : ∀ᶠ x in 𝓝 p.val, (P (b x)).1 = c (f x))
    (hvert : ∀ᶠ q in 𝓝 p, (P (b q.val)).2 = v q)
    [IsManifold I(d) ω Y] :
    canonicalTransition a b p.val =
      canonicalTransition (chartAt V(d) y) c y * canonicalTransition u v p := by
  let t := chartAt V(d) y
  have ht : t ∈ maximalAtlas I(d) ω Y := chart_mem_maximalAtlas _
  have ht₀ : y ∈ t.source := mem_chart_source _ _
  have hx := (h.2.2.1 p).mp hp
  have hz := a.map_source hx
  have hd := ((analytic_maximal_transition h.1 hb hx hb₀).differentiableAt (by simp)).hasFDerivAt
  have he := ((analytic_maximal_transition ht hc ht₀ hc₀).differentiableAt (by simp)).hasFDerivAt
  have hP := P.hasFDerivAt.comp (a p.val) hd
  have hi := P.hasFDerivAt.fst (x := a p.val)
  have ht' : t y = (P (a p.val)).1 := by rw [fiber_slice_value h hp]
  have hfirst : (fun w ↦ (P (b (a.symm w))).1) =ᶠ[𝓝 (a p.val)]
      (c ∘ t.symm) ∘ (fun w ↦ (P w).1) := by
    have h' := (a.continuousAt_symm hz).tendsto
    rw [a.left_inv hx] at h'
    filter_upwards [a.open_target.eventually_mem hz, h'.eventually hbase] with w hw hw'
    have hb' := h.2.1 _ (a.map_target hw)
    rw [a.right_inv hw] at hb'
    change (P (b (a.symm w))).1 = c (t.symm (P w).1)
    rw [hw', hb'.2, t.left_inv hb'.1]
  let D := fderiv ℂ (b ∘ a.symm) (a p.val)
  change D.toLinearMap.det = _ * _
  rw [← LinearMap.det_conj D.toLinearMap P.toLinearEquiv]
  apply det_fiber_blocks
  · intro w
    rw [ht'] at he
    have d := hP.fst.unique ((he.comp (a p.val) hi).congr_of_eventuallyEq hfirst)
    have e : (P (D (P.symm w))).1 =
        (fderiv ℂ (c ∘ t.symm) (P (a p.val)).1) (P (P.symm w)).1 :=
      congrArg (fun L ↦ L (P.symm w)) d
    rw [P.apply_symm_apply, ← ht'] at e
    exact e
  · intro z
    let j := (0 : V(r) →L[ℂ] V(d)).prod (ContinuousLinearMap.id ℂ V(r))
    have hj : HasFDerivAt (fun w ↦ (t y,w)) j (u p) :=
      (hasFDerivAt_const (t y) _).prodMk (hasFDerivAt_id _)
    have hq : P.symm (t y,u p) = a p.val := by rw [← fiber_slice_value h hp, P.symm_apply_apply]
    have hv : v ∘ u.symm =ᶠ[𝓝 (u p)] fun w ↦
        (P (b (a.symm (P.symm (t y,w))))).2 := by
      have h' := (u.continuousAt_symm (u.map_source hp)).tendsto
      rw [u.left_inv hp] at h'
      filter_upwards [u.open_target.eventually_mem (u.map_source hp), h'.eventually hvert]
        with w hw hw'
      have hi' := fiber_slice_value h (u.map_target hw)
      rw [u.right_inv hw] at hi'
      rw [comp_apply, ← hw', ← hi', P.symm_apply_apply,
        a.left_inv ((h.2.2.1 _).mp (u.map_target hw))]
    rw [← hq] at hP
    have d := ((hP.comp (u p) (P.symm.hasFDerivAt.comp _ hj)).snd.congr_of_eventuallyEq hv).fderiv
    rw [hq] at d
    exact congrArg (fun L ↦ L z) d.symm


section Adapted
variable [IsManifold I(n) ω X] [ChartedSpace V(r) Fib(f,y)] [IsManifold I(r) ω Fib(f,y)]
    (A : Chart r Fib(f,y) → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice f y P (A e) e.val)

include hA in
/-- The direct image in the distinguished base coordinates on an
actual compact connected fiber, for every adapted chart of its atlas. -/
theorem exists_anticanonicalImage_of_fiber [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)] :
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
      ∀ c (e : Chart r Fib(f,y)) q, q ∈ e.val.source →
        (E c).val q = c • (canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) q.val) := by
  apply exists_anticanonicalImage_equiv A (fun e ↦ (hA e).1)
    (fun e q hq ↦ ((hA e).2.2.1 q).mp hq)
    (fun e g _ he hg ↦ fiber_transition_det (hA e) (hA g) he hg)
  intro q
  let e := achart V(r) q
  let g := achart V(n) q.val
  have hq : q ∈ e.val.source := mem_chart_source _ _
  have hg : q.val ∈ g.val.source := mem_chart_source _ _
  have h : (e.val.symm (e.val q)).val ∈ g.val.source := by rwa [e.val.left_inv hq]
  have hd : ContMDiffAt I(r) I(n) ω (Subtype.val : Fib(f,y) → X) q := by
    rw [contMDiffAt_iff_of_mem_maximalAtlas (subset_maximalAtlas e.property)
      (subset_maximalAtlas g.property) hq hg]
    exact ⟨continuous_subtype_val.continuousAt,
      (fiber_inclusion_chart (A e) e.val (hA e) g (e.val.map_source hq) h).1.contDiffWithinAt⟩
  exact hd.mdifferentiableAt (by simp)

variable [IsManifold I(d) ω Y]

include hA in
/-- Identification with the dual canonical line of the base. The same
linear isomorphism carries every base multivector to its tensor
representative in every compatible triple of maximal frames. -/
theorem exists_anticanonicalImage_baseEquiv [CompactSpace Fib(f,y)] [ConnectedSpace Fib(f,y)] :
    ∃ E : Dual ℂ (CanonicalLine d Y y) ≃ₗ[ℂ]
        ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
      ∀ (β : Dual ℂ (CanonicalLine d Y y)) (p : Fib(f,y)),
      ∀ c ∈ maximalAtlas I(d) ω Y, y ∈ c.source →
      ∀ b ∈ maximalAtlas I(n) ω X, p.val ∈ b.source →
      ∀ v ∈ maximalAtlas I(r) ω Fib(f,y), p ∈ v.source →
        (∀ᶠ x in 𝓝 p.val, (P (b x)).1 = c (f x)) →
        (∀ᶠ q in 𝓝 p, (P (b q.val)).2 = v q) →
        (E β).val p = β (canonicalFrame c y) •
          (canonicalFrame v p ⊗ₜ[ℂ] anticanonicalFrame b p.val) := by
  obtain ⟨L, hL⟩ := exists_anticanonicalImage_of_fiber A hA
  let t := chartAt V(d) y
  have ht : t ∈ maximalAtlas I(d) ω Y := chart_mem_maximalAtlas _
  have hy : y ∈ t.source := mem_chart_source _ _
  let E := (anticanonicalCoordinates ht hy).trans L
  refine ⟨E, ?_⟩
  intro β p c hc hy' b hb hx v hv hp hbase hvert
  let e := achart V(r) p
  have he : p ∈ e.val.source := mem_chart_source _ _
  have hu := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  have ha := (hA e).1
  have hx' := ((hA e).2.2.1 p).mp he
  have hdet := canonicalTransition_fiber_base (hA e) hb hc hy' he hx hbase hvert
  have heq := (canonicalCoordinates ht hy).symm_apply_apply (canonicalFrame c y)
  rw [canonicalCoordinates_symm_apply, canonicalCoordinates_apply, canonicalCoeff_frame ht hc hy hy']
    at heq
  have hβ : β (canonicalFrame c y) = canonicalTransition t c y * β (canonicalFrame t y) := by
    conv_lhs => rw [← heq, map_smul, smul_eq_mul]
  apply (anticanonicalCoeff_bijective hv hb hp hx).injective
  rw [anticanonicalCoeff_change hv hu hb ha hp he hx hx', hdet, LinearEquiv.trans_apply,
    hL _ e p he, map_smul, anticanonicalCoeff_frame hu ha he hx', map_smul,
    anticanonicalCoeff_frame hv hb hp hx, anticanonicalCoordinates_apply,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, hβ]
  have hm := canonicalTransition_mul hv hu hv hp he hp
  rw [canonicalTransition_self hp] at hm
  change _ = canonicalTransition t c y * _
  calc
    _ = canonicalTransition t c y * (canonicalTransition v e.val p *
        canonicalTransition e.val v p) * β (canonicalFrame t y) := by ac_rfl
    _ = _ := by rw [hm, mul_one]

end Adapted

/-- The anticanonical direct image of a holomorphic submersion at a
compact connected fiber. The atlas and the splitting are constructed.
This includes every fiber of a proper submersion with connected fibers. -/
theorem exists_anticanonicalImage_of_submersion [IsManifold I(n) ω X] [IsManifold I(d) ω Y]
    (hf : ContMDiff I(n) I(d) ω f) (hs : ∀ x, Surjective (mfderiv I(n) I(d) f x))
    (hk : IsCompact (f ⁻¹' {y})) (hc : IsConnected (f ⁻¹' {y})) :
    ∃ (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (M : ChartedSpace V(n - d) Fib(f,y)),
      letI := M
      IsManifold I(n - d) ω Fib(f,y) ∧
      (∃ A : Chart (n - d) Fib(f,y) → OpenPartialHomeomorph X V(n),
        ∀ e, IsFiberSlice f y P (A e) e.val) ∧
      ∃ E : Dual ℂ (CanonicalLine d Y y) ≃ₗ[ℂ]
          ↥(anticanonicalImage (Subtype.val : Fib(f,y) → X)),
        ∀ (β : Dual ℂ (CanonicalLine d Y y)) (p : Fib(f,y)),
        ∀ c ∈ maximalAtlas I(d) ω Y, y ∈ c.source →
        ∀ b ∈ maximalAtlas I(n) ω X, p.val ∈ b.source →
        ∀ v ∈ maximalAtlas I(n - d) ω Fib(f,y), p ∈ v.source →
          (∀ᶠ x in 𝓝 p.val, (P (b x)).1 = c (f x)) →
          (∀ᶠ q in 𝓝 p, (P (b q.val)).2 = v q) →
          (E β).val p = β (canonicalFrame c y) •
            (canonicalFrame v p ⊗ₜ[ℂ] anticanonicalFrame b p.val) := by
  let : CompactSpace Fib(f,y) := isCompact_iff_compactSpace.mp hk
  let : ConnectedSpace Fib(f,y) := isConnected_iff_connectedSpace.mp hc
  obtain ⟨P,z,u,hslice,M,hM,_,hu⟩ :=
    submersion_fiber_atlas hf hs (Set.preimage_singleton_nonempty.mp hc.nonempty)
  let := M
  let := hM
  obtain ⟨A,hA⟩ := exists_adapted_fiber_chart_choice z u hu (fun p ↦ (hslice p).2)
  exact ⟨P,M,hM,⟨A,hA⟩,exists_anticanonicalImage_baseEquiv A hA⟩

end LeanGeometry.Kahler
