module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
public import Mathlib.Topology.Maps.Proper.Basic

/-! # Embedding a quotient chart by a proper map separating the orbits -/

public section
namespace LeanGeometry

open Set Topology

/-- A continuous closed map induces an embedding on the quotient of an
open set when its fibers there are precisely the full quotient fibers. -/
private theorem exists_isEmbedding_of_isClosedMap
    {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
    {U : Set A} (π : A → B) (F : A → Y) (y₀ : Y)
    (hU : IsOpen U) (hπ : ContinuousOn π U) (ho : IsOpenMap (U.domRestrict π))
    (hc : Continuous F) (hcl : IsClosedMap F)
    (hf : ∀ x ∈ U, ∀ z, F x = F z ↔ z ∈ U ∧ π x = π z) :
    ∃ P : B → Y, (∀ x ∈ U, P (π x) = F x) ∧ IsEmbedding (fun q : π '' U ↦ P q.val) := by
  have ht : Function.FactorsThrough (U.domRestrict F) (U.domRestrict π) :=
    fun x z h ↦ (hf x x.property z).mpr ⟨z.property, h⟩
  let P := Function.extend (U.domRestrict π) (U.domRestrict F) (fun _ ↦ y₀)
  have hP (x : A) (hx : x ∈ U) : P (π x) = F x := ht.extend_apply _ ⟨x, hx⟩
  let p := imageFactorization π U
  have hp : IsQuotientMap p :=
    (ho.codRestrict _).isQuotientMap (hπ.domRestrict.subtype_mk _) imageFactorization_surjective
  let G := fun q : π '' U ↦ P q.val
  have hG : Continuous G := by
    rw [hp.continuous_iff, show G ∘ p = U.domRestrict F from funext fun x ↦ hP x x.property]
    exact hc.continuousOn.domRestrict
  refine ⟨P, hP, ⟨⟨hG.le_induced.antisymm ?_⟩, ?_⟩⟩
  · intro s hs
    have hw : IsOpen (Subtype.val '' (p ⁻¹' s)) :=
      hU.isOpenMap_subtype_val _ (hs.preimage hp.continuous)
    refine ⟨_, isClosedMap_iff_kernImage.mp hcl hw, ?_⟩
    ext q
    obtain ⟨x, rfl⟩ := hp.surjective q
    change P (π x) ∈ kernImage F (Subtype.val '' (p ⁻¹' s)) ↔ p x ∈ s
    rw [hP x x.property]
    constructor
    · intro hm
      obtain ⟨v, hv, he⟩ := hm (x := x.val) rfl
      rwa [← (Subtype.ext he : v = x)]
    · intro hx z hz
      obtain ⟨hu, he⟩ := (hf x x.property z).mp hz.symm
      have h : p x = p ⟨z, hu⟩ := Subtype.ext he
      exact ⟨⟨z, hu⟩, show p ⟨z, hu⟩ ∈ s from h ▸ hx, rfl⟩
  · intro q r he
    obtain ⟨x, rfl⟩ := hp.surjective q
    obtain ⟨z, rfl⟩ := hp.surjective r
    change P (π x) = P (π z) at he
    rw [hP x x.property, hP z z.property] at he
    exact Subtype.ext ((hf x x.property z).mp he).2

namespace Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] {w : ↥(closedForms (n + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (n + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin n → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

/-- A proper map whose fibers are the orbits of the transverse stabilizer
descends on the chart and embeds the chart image in the target. -/
theorem exists_isEmbedding_comp_proj_of_isProperMap {Y : Type*} [TopologicalSpace Y]
    (F : E → Y) (hF : IsProperMap F)
    (he : ∀ z v, F z = F v ↔ ∃ g : H, C.ρ g z = v) :
    ∃ P : Q → Y, (∀ z ∈ C.U, P (C.proj z) = F z) ∧
      IsEmbedding (fun q : C.V ↦ P q.val) := by
  rw [← C.image_proj]
  refine exists_isEmbedding_of_isClosedMap C.proj F (F 0) C.isOpen_U
    C.continuousOn_proj C.isOpenMap_proj hF.continuous hF.isClosedMap ?_
  intro z hz v
  rw [he]
  constructor
  · rintro ⟨g, rfl⟩
    let : SMul H (Fin (n + 1 - 1) → ℂ) := (linearSliceAction C.ρ).toSMul
    exact ⟨C.U.smul_mem' g hz, (Quotient.sound (orbitRel_apply.mpr
      ⟨g.val, (C.σ_equivariant z hz g).symm⟩)).symm⟩
  · rintro ⟨hv, hq⟩
    obtain ⟨a, ha⟩ := orbitRel_apply.mp (Quotient.exact hq.symm)
    obtain ⟨g, -, hg⟩ := (C.smul_eq_iff z hz v hv a).mp ha
    exact ⟨g, hg⟩

end Kahler.IsPositiveForm.CircleQuotientChart
end LeanGeometry
