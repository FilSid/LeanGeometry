module

public import LeanGeometry.Geometry.Complex.CanonicalLine
public import LeanGeometry.Geometry.Complex.ClosedForms
public import Mathlib.LinearAlgebra.Contraction
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The anticanonical direct image on a compact connected fiber

We use the actual tensor product of top covectors on the fiber and
dual top covectors on the total space. Holomorphy is tested in every
pair of maximal analytic charts. In frames with equal transition
determinants the tensor coefficients agree, hence define a single
holomorphic function on the fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Function IsManifold Module
open scoped ContDiff Manifold TensorProduct Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]

/-- The coordinate multivector dual to the canonical frame on the source of the chart. -/
@[expose] noncomputable def anticanonicalFrame (a : OpenPartialHomeomorph X V(n)) (x : X) :
    Dual ℂ (CanonicalLine n X x) where
  toFun := canonicalCoeff a x
  map_add' s t := by simp only [canonicalCoeff, add_apply, mul_add]
  map_smul' c s := by
    simp only [canonicalCoeff, smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]

/-- Coefficient in the tensor frame given by a fiber chart and an ambient chart. -/
@[expose] noncomputable def anticanonicalCoeff
    (u : OpenPartialHomeomorph N V(r)) (a : OpenPartialHomeomorph X V(n)) (p : N) (x : X) :
    (CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((anticanonicalFrame u p).smulRight
    (Dual.eval ℂ (CanonicalLine n X x) (canonicalFrame a x)))

/-- The coefficient of a simple tensor uses evaluation on the ambient top covector. -/
theorem anticanonicalCoeff_tmul
    (u : OpenPartialHomeomorph N V(r)) (a : OpenPartialHomeomorph X V(n)) (p : N) (x : X)
    (α : CanonicalLine r N p) (β : Dual ℂ (CanonicalLine n X x)) :
    anticanonicalCoeff u a p x (α ⊗ₜ[ℂ] β) =
      canonicalCoeff u p α * β (canonicalFrame a x) := rfl

/-- The space of holomorphic sections of K_N ⊗ ι* K_X⁻¹.
For a fiber inclusion this is the fiber of the direct image. -/
@[expose] noncomputable def anticanonicalImage (ι : N → X) :
    Submodule ℂ (∀ p : N, CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X (ι p))) where
  carrier := {s | ∀ u ∈ maximalAtlas I(r) ω N, ∀ a ∈ maximalAtlas I(n) ω X,
    ∀ p ∈ u.source, ι p ∈ a.source →
      MDifferentiableAt I(r) 𝓘(ℂ, ℂ) (fun q ↦ anticanonicalCoeff u a q (ι q) (s q)) p}
  zero_mem' u _ a _ p _ _ := by
    simp only [Pi.zero_apply, map_zero]
    exact mdifferentiableAt_const
  add_mem' {s t} hs ht u hu a ha p hp hx := by
    simp only [Pi.add_apply, map_add]
    exact (hs u hu a ha p hp hx).add (ht u hu a ha p hp hx)
  smul_mem' c s hs u hu a ha p hp hx := by
    simp only [Pi.smul_apply, map_smul]
    exact (hs u hu a ha p hp hx).const_smul c

variable [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    {u v : OpenPartialHomeomorph N V(r)} {a b : OpenPartialHomeomorph X V(n)} {p : N} {x : X}

omit [IsManifold I(r) ω N] in
/-- Evaluation on a base canonical frame identifies the anticanonical line with ℂ. -/
@[expose] noncomputable def anticanonicalCoordinates (ha : a ∈ maximalAtlas I(n) ω X)
    (hx : x ∈ a.source) : Dual ℂ (CanonicalLine n X x) ≃ₗ[ℂ] ℂ :=
  (canonicalCoordinates ha hx).symm.dualMap.trans (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ)

omit [IsManifold I(r) ω N] in
theorem anticanonicalCoordinates_apply (ha : a ∈ maximalAtlas I(n) ω X)
    (hx : x ∈ a.source) (β : Dual ℂ (CanonicalLine n X x)) :
    anticanonicalCoordinates ha hx β = β (canonicalFrame a x) := by
  change β ((canonicalCoordinates ha hx).symm 1) = _
  rw [canonicalCoordinates_symm_apply, one_smul]

/-- In any pair of holomorphic coordinate frames the scalar coefficient
is a linear isomorphism of the tensor line with ℂ. -/
theorem anticanonicalCoeff_bijective
    (hu : u ∈ maximalAtlas I(r) ω N) (ha : a ∈ maximalAtlas I(n) ω X)
    (hp : p ∈ u.source) (hx : x ∈ a.source) :
    Bijective (anticanonicalCoeff u a p x) := by
  let L := (TensorProduct.congr (canonicalCoordinates hu hp)
    (anticanonicalCoordinates ha hx)).trans (TensorProduct.lid ℂ ℂ)
  suffices anticanonicalCoeff u a p x = L.toLinearMap by
    rw [this]
    exact L.bijective
  apply TensorProduct.ext'
  intro α β
  rw [anticanonicalCoeff_tmul, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul,
    canonicalCoordinates_apply, anticanonicalCoordinates_apply]

/-- Both transition determinants occur with opposite directions in the
tensor coefficient. The ambient multiplier acts on the dual line. -/
theorem anticanonicalCoeff_change
    (hu : u ∈ maximalAtlas I(r) ω N) (hv : v ∈ maximalAtlas I(r) ω N)
    (ha : a ∈ maximalAtlas I(n) ω X) (hb : b ∈ maximalAtlas I(n) ω X)
    (hp : p ∈ u.source) (hp' : p ∈ v.source) (hx : x ∈ a.source) (hx' : x ∈ b.source)
    (s : CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) :
    anticanonicalCoeff u a p x s =
      canonicalTransition u v p * canonicalTransition b a x * anticanonicalCoeff v b p x s := by
  have he := (canonicalCoordinates hb hx').symm_apply_apply (canonicalFrame a x)
  rw [canonicalCoordinates_symm_apply, canonicalCoordinates_apply,
    canonicalCoeff_frame hb ha hx' hx] at he
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, map_add, hs, ht, mul_add]
  | tmul α β =>
    rw [anticanonicalCoeff_tmul, anticanonicalCoeff_tmul, canonicalCoeff_change hu hv hp hp',
      ← he, map_smul, smul_eq_mul]
    ac_rfl

/-- The tensor product of the two coordinate frames has unit coefficient. -/
theorem anticanonicalCoeff_frame
    (hu : u ∈ maximalAtlas I(r) ω N) (ha : a ∈ maximalAtlas I(n) ω X)
    (hp : p ∈ u.source) (hx : x ∈ a.source) :
    anticanonicalCoeff u a p x (canonicalFrame u p ⊗ₜ[ℂ] anticanonicalFrame a x) = 1 := by
  rw [anticanonicalCoeff_tmul, canonicalCoeff_frame hu hu hp hp, canonicalTransition_self hp, one_mul]
  exact (canonicalCoeff_frame ha ha hx hx).trans (canonicalTransition_self hx)


variable {ι : N → X} (A : Chart r N → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, A e ∈ maximalAtlas I(n) ω X)
    (hmem : ∀ (e : Chart r N) q, q ∈ e.val.source → ι q ∈ (A e).source)
    (hdet : ∀ (e g : Chart r N) q, q ∈ e.val.source → q ∈ g.val.source →
      canonicalTransition (A e) (A g) (ι q) = canonicalTransition e.val g.val q)

include hA hmem hdet in
private theorem adapted_coeff_eq (e g : Chart r N) {q : N}
    (he : q ∈ e.val.source) (hg : q ∈ g.val.source) :
    anticanonicalCoeff e.val (A e) q (ι q) = anticanonicalCoeff g.val (A g) q (ι q) := by
  have hu := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  have hv := subset_maximalAtlas (I := I(r)) (n := ω) g.property
  apply LinearMap.ext
  intro s
  rw [anticanonicalCoeff_change hu hv (hA e) (hA g) he hg (hmem e q he) (hmem g q hg),
    hdet g e q hg he, canonicalTransition_mul hu hv hu he hg he, canonicalTransition_self he,
    one_mul]

include hA hmem hdet in
/-- A holomorphic section in frames with matching transition determinants
has one constant coefficient on a compact connected fiber. -/
theorem anticanonicalImage_exists_eq_const [CompactSpace N] [PreconnectedSpace N]
    (s : ↥(anticanonicalImage ι)) :
    ∃ c : ℂ, ∀ (e : Chart r N) q, q ∈ e.val.source →
      anticanonicalCoeff e.val (A e) q (ι q) (s.val q) = c := by
  let f := fun q ↦ anticanonicalCoeff (chartAt V(r) q) (A (achart V(r) q)) q (ι q) (s.val q)
  have he (e : Chart r N) (q : N) (hq : q ∈ e.val.source) :
      anticanonicalCoeff e.val (A e) q (ι q) (s.val q) = f q :=
    DFunLike.congr_fun (adapted_coeff_eq A hA hmem hdet e (achart V(r) q) hq
      (mem_chart_source _ _)) _
  have hf : MDifferentiable I(r) 𝓘(ℂ, ℂ) f := by
    intro q
    let e := achart V(r) q
    have hq : q ∈ e.val.source := mem_chart_source _ _
    apply (s.property e.val (subset_maximalAtlas e.property) (A e) (hA e) q hq
      (hmem e q hq)).congr_of_eventuallyEq
    filter_upwards [e.val.open_source.eventually_mem hq] with p hp
    exact (he e p hp).symm
  obtain ⟨c, hc⟩ := hf.exists_eq_const_of_compactSpace
  exact ⟨c, fun e q hq ↦ (he e q hq).trans (congrFun hc q)⟩

include hA hmem hdet in
/-- Matching Jacobians give a holomorphic nowhere-vanishing tensor frame,
also for noncompact fibers. The holomorphicity test uses the full atlas. -/
theorem exists_anticanonicalImage_frame (hι : MDifferentiable I(r) I(n) ι) :
    ∃ s : ↥(anticanonicalImage ι), ∀ (e : Chart r N) q, q ∈ e.val.source →
      s.val q = canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) (ι q) := by
  let s := fun q ↦ canonicalFrame (chartAt V(r) q) q ⊗ₜ[ℂ]
    anticanonicalFrame (A (achart V(r) q)) (ι q)
  have he (e : Chart r N) (q : N) (hq : q ∈ e.val.source) :
      anticanonicalCoeff e.val (A e) q (ι q) (s q) = 1 := by
    let g := achart V(r) q
    have hg : q ∈ g.val.source := mem_chart_source _ _
    rw [adapted_coeff_eq A hA hmem hdet e g hq hg]
    exact anticanonicalCoeff_frame (subset_maximalAtlas g.property) (hA g) hg (hmem g q hg)
  have hm : s ∈ anticanonicalImage ι := by
    intro u hu a ha p hp hx
    let e := achart V(r) p
    have hq : p ∈ e.val.source := mem_chart_source _ _
    have hE := subset_maximalAtlas (I := I(r)) (n := ω) e.property
    have h₁ := canonicalTransition_analytic hu hE hp hq
    have h₂ := canonicalTransition_analytic (hA e) ha (hmem e p hq) hx
    apply ((h₁.mdifferentiableAt (by simp)).mul
      ((h₂.mdifferentiableAt (by simp)).comp p (hι p))).congr_of_eventuallyEq
    filter_upwards [u.open_source.eventually_mem hp, e.val.open_source.eventually_mem hq,
      (hι p).continuousAt.eventually (a.open_source.eventually_mem hx)] with q hq₁ hq₂ hq₃
    rw [anticanonicalCoeff_change hu hE ha (hA e) hq₁ hq₂ hq₃ (hmem e q hq₂),
      he e q hq₂, mul_one]
    rfl
  refine ⟨⟨s, hm⟩, fun e q hq ↦ ?_⟩
  have hE := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  apply (anticanonicalCoeff_bijective hE (hA e) hq (hmem e q hq)).injective
  exact (he e q hq).trans (anticanonicalCoeff_frame hE (hA e) hq (hmem e q hq)).symm

include hA hmem hdet in
/-- The adapted tensor frame spans the holomorphic direct image over a
nonempty compact connected fiber, with the scalar recorded in every chart. -/
theorem exists_anticanonicalImage_equiv [CompactSpace N] [PreconnectedSpace N] [Nonempty N]
    (hι : MDifferentiable I(r) I(n) ι) :
    ∃ E : ℂ ≃ₗ[ℂ] ↥(anticanonicalImage ι), ∀ c (e : Chart r N) q, q ∈ e.val.source →
      (E c).val q = c • (canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) (ι q)) := by
  obtain ⟨s, hs⟩ := exists_anticanonicalImage_frame A hA hmem hdet hι
  let E := LinearMap.toSpanSingleton ℂ _ s
  have hE (c : ℂ) (e : Chart r N) (q : N) (hq : q ∈ e.val.source) :
      (E c).val q = c • (canonicalFrame e.val q ⊗ₜ[ℂ] anticanonicalFrame (A e) (ι q)) :=
    congrArg (c • ·) (hs e q hq)
  have hc (c : ℂ) (e : Chart r N) (q : N) (hq : q ∈ e.val.source) :
      anticanonicalCoeff e.val (A e) q (ι q) ((E c).val q) = c := by
    rw [hE c e q hq, map_smul, anticanonicalCoeff_frame (subset_maximalAtlas e.property)
      (hA e) hq (hmem e q hq), smul_eq_mul, mul_one]
  have hbij : Bijective E := by
    constructor
    · intro c c' h
      obtain ⟨q⟩ := ‹Nonempty N›
      let e := achart V(r) q
      have hq : q ∈ e.val.source := mem_chart_source _ _
      exact (hc c e q hq).symm.trans (by rw [h, hc c' e q hq])
    · intro t
      obtain ⟨c, ht⟩ := anticanonicalImage_exists_eq_const A hA hmem hdet t
      refine ⟨c, Subtype.ext (funext fun q ↦ ?_)⟩
      let e := achart V(r) q
      have hq : q ∈ e.val.source := mem_chart_source _ _
      apply (anticanonicalCoeff_bijective (subset_maximalAtlas e.property) (hA e)
        hq (hmem e q hq)).injective
      exact (hc c e q hq).trans (ht e q hq).symm
  exact ⟨LinearEquiv.ofBijective E hbij, hE⟩

end LeanGeometry.Kahler
