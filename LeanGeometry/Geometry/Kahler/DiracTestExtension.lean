module

public import Mathlib.Analysis.Distribution.TestFunction
public import LeanGeometry.Geometry.Kahler.DiracExtension

/-! # Extending a family of smooth scalar tests in one exterior parity -/

public section
namespace LeanGeometry.Kahler.PolySection

open KAWA Filter
open scoped ContDiff Manifold Topology Distributions

noncomputable section

local notation "Idx(" n "," b ")" => {I : Finset (Fin n) // Finset.card I % 2 = b}
local notation "V(" n ")" => (Fin n → ℂ)
local notation "W(" n ")" => (Finset (Fin n) → ℂ)

variable {n : ℕ} {Ω : TopologicalSpace.Opens V(n)}

section Pack

variable {b : ℕ}

private def pack (v : Idx(n,b) → 𝓓(Ω, ℂ)) : V(n) → W(n) :=
  fun z I ↦ if h : I.card % 2 = b then v ⟨I, h⟩ z else 0

private theorem pack_smooth (v : Idx(n,b) → 𝓓(Ω, ℂ)) : ContDiff ℝ ∞ (pack v) := by
  refine contDiff_pi.mpr fun I ↦ ?_
  by_cases h : I.card % 2 = b
  · simp only [pack, dite_eq_left h]
    exact (v ⟨I, h⟩).contDiff
  simp only [pack, dite_eq_right h]
  exact contDiff_const

private theorem pack_support (v : Idx(n,b) → 𝓓(Ω, ℂ)) :
    HasCompactSupport (pack v) ∧ tsupport (pack v) ⊆ ⋃ i, tsupport (v i) := by
  have hc : IsCompact (⋃ i, tsupport (v i)) := isCompact_iUnion fun i ↦ (v i).hasCompactSupport
  have hs : tsupport (pack v) ⊆ ⋃ i, tsupport (v i) := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    by_contra hn
    apply hz
    funext I
    by_cases h : I.card % 2 = b
    · rw [pack, dite_eq_left h]
      exact image_eq_zero_of_notMem_tsupport fun hi ↦ hn (Set.mem_iUnion.mpr ⟨_, hi⟩)
    rw [pack, dite_eq_right h]
    rfl
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

private def testVector : (Idx(n,b) → 𝓓(Ω, ℂ)) →ₗ[ℂ] 𝓓(Ω, W(n)) where
  toFun v := ⟨pack v, pack_smooth v, (pack_support v).1, (pack_support v).2.trans
    (Set.iUnion_subset fun i ↦ (v i).tsupport_subset)⟩
  map_add' v w := by
    refine TestFunction.ext fun z ↦ funext fun I ↦ ?_
    change pack (v + w) z I = pack v z I + pack w z I
    by_cases h : I.card % 2 = b
    · simp only [pack, dite_eq_left h, Pi.add_apply, add_apply]
    simp only [pack, dite_eq_right h, add_zero]
  map_smul' c v := by
    refine TestFunction.ext fun z ↦ funext fun I ↦ ?_
    change pack (c • v) z I = c • pack v z I
    by_cases h : I.card % 2 = b
    · simp only [pack, dite_eq_left h, Pi.smul_apply, smul_apply]
    simp only [pack, dite_eq_right h, smul_zero]

end Pack

variable {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] {w : ↥(closedForms n X)}
  (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (e : Chart n X)

private def extendVector (hΩ : (Ω : Set V(n)) ⊆ e.val.target) :
    𝓓(Ω, W(n)) →ₗ[ℂ] PolySection hw f where
  toFun v := extend hw f e v v.contDiff v.hasCompactSupport (v.tsupport_subset.trans hΩ)
  map_add' v w := extend_add hw f e v v.contDiff v.hasCompactSupport (v.tsupport_subset.trans hΩ)
    w w.contDiff w.hasCompactSupport (w.tsupport_subset.trans hΩ)
  map_smul' c v := extend_smul hw f e v v.contDiff v.hasCompactSupport
    (v.tsupport_subset.trans hΩ) c

variable (b : ℕ) (hΩ : (Ω : Set V(n)) ⊆ e.val.target)

/-- Complex-linear extension of the chart coefficients of parity `b`. -/
def extendGrade : (Idx(n,b) → 𝓓(Ω, ℂ)) →ₗ[ℂ] ↥(grade hw f b) :=
  ((extendVector hw f e hΩ).comp testVector).codRestrict (grade hw f b) (by
    intro v
    let u := testVector v
    refine extend_mem_grade hw f e u u.contDiff u.hasCompactSupport
      (u.tsupport_subset.trans hΩ) ?_
    intro z I hI
    exact dite_eq_right hI)

/-- Extension recovers every supplied coordinate, even off the test domain. -/
@[simp] theorem extendGrade_coeff (v : Idx(n,b) → 𝓓(Ω, ℂ)) (z : V(n)) (I : Idx(n,b)) :
    (extendGrade hw f e b hΩ v).val.coeff e z I.val = v I z := by
  let u := testVector v
  change (extend hw f e u u.contDiff u.hasCompactSupport
    (u.tsupport_subset.trans hΩ)).coeff e z I.val = _
  rw [extend_coeff]
  exact dite_eq_left I.property

/-- A single scalar test supplies one exterior basis coordinate. -/
theorem extendGrade_coeff_single (I : Idx(n,b)) (v : 𝓓(Ω, ℂ)) (z : V(n)) :
    (extendGrade hw f e b hΩ (Pi.single I v)).val.coeff e z = Pi.single I.val (v z) := by
  funext J
  by_cases h : J.card % 2 = b
  · let J' : Idx(n,b) := ⟨J, h⟩
    rw [show J = J'.val from rfl, extendGrade_coeff]
    by_cases h' : J' = I
    · rw [h', Pi.single_eq_same, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne (fun he ↦ h' (Subtype.ext he))]
    rfl
  · let u := testVector (Ω := Ω) (b := b) (Pi.single I v)
    change (extend hw f e u u.contDiff u.hasCompactSupport
      (u.tsupport_subset.trans hΩ)).coeff e z J = _
    have hn : J ≠ I.val := fun he ↦ h (he.symm ▸ I.property)
    rw [extend_coeff, Pi.single_eq_of_ne hn]
    exact dite_eq_right h

/-- All chart representatives vanish locally off the union of the test supports. -/
theorem extendGrade_coeff_eventually_eq_zero (v : Idx(n,b) → 𝓓(Ω, ℂ))
    (q : Chart n X) {z : V(n)} (hz : z ∈ q.val.target)
    (hout : q.val.symm z ∉ e.val.symm '' (⋃ i, tsupport (v i))) :
    (extendGrade hw f e b hΩ v).val.coeff q =ᶠ[𝓝 z] 0 := by
  let u := testVector v
  exact extend_coeff_eventually_eq_zero hw f e u u.contDiff u.hasCompactSupport
    (u.tsupport_subset.trans hΩ) q hz (fun h ↦ hout (Set.image_mono (pack_support v).2 h))

end
end LeanGeometry.Kahler.PolySection
