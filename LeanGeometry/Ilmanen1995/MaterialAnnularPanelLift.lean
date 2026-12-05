module

public import LeanGeometry.Ilmanen1995.MaterialAnnulusSubdivisions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Lifting a genuine chord panel to the actual cut-open annulus -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology Schoenflies
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => ℝ × ℝ
local notation "Q" => Schoenflies.Plane

/-- Identify one physical panel with its corresponding strip of the actual
material annulus. The coordinate at zero depth still specifies its visit.
Injectivity is needed only for this panel, so different panels may have
coincident physical portions of the original boundary. -/
public theorem exists_materialPanel_projectionHomeomorph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (A : S¹ × I → X) (hA : IsClosedEmbedding A) (p : X → Q)
    {l r : ℝ} (θ : ℝ → S¹) (hθ : Continuous θ) (hθInj : InjOn θ (Icc l r))
    {u₀ u₁ : ℝ} (hOrder : u₀ ≤ u₁)
    {q D : ℝ → ℝ} (hq : ContinuousOn q (Icc u₀ u₁)) (hD : ContinuousOn D (Icc u₀ u₁))
    (hqMono : StrictMonoOn q (Icc u₀ u₁)) (hq0 : q u₀ = l) (hq1 : q u₁ = r)
    (hPos : ∀ t ∈ Icc u₀ u₁, 0 < D t)
    (P : Plane → ℂ) {W : Set Plane} (hP : ContinuousOn P W) :
    let Z : Set Plane := {z | ∃ t ∈ Icc u₀ u₁, z.1 = q t ∧ z.2 ∈ Icc 0 (D t)}
    Z ⊆ W → InjOn P Z →
    (∀ t ∈ Icc u₀ u₁, ∀ u : I, p (A (θ (q t),u)) =
      complexToSchoenfliesPlane (P (q t,u.val*D t))) →
    ∃ H : ↥(P '' Z) ≃ₜ ↥(materialAnnulusOver A (θ '' Icc l r)),
      (∀ z, p (H z).val = complexToSchoenfliesPlane z.val) ∧
      ∀ (z : ↥(P '' Z)) t, t ∈ Icc u₀ u₁ → ∀ u : I,
        z.val = P (q t,u.val*D t) ↔ (H z).val = A (θ (q t),u) := by
  intro Z hZW hInj hRead
  let Rect := ↥(Icc u₀ u₁) × I
  let c (z : Rect) : Plane := (q z.1.val,z.2.val*D z.1.val)
  let f (z : Rect) : ℂ := P (c z)
  let g (z : Rect) : X := A (θ (q z.1.val),z.2)
  have hC (z : Rect) : c z ∈ Z := by
    refine ⟨z.1.val,z.1.property,rfl,?_⟩
    exact ⟨mul_nonneg z.2.property.1 (hPos _ z.1.property).le,
      mul_le_of_le_one_left (hPos _ z.1.property).le z.2.property.2⟩
  have hCcont : Continuous c := by
    have hq' : Continuous (fun z : Rect ↦ q z.1.val) := hq.domRestrict.comp continuous_fst
    have hD' : Continuous (fun z : Rect ↦ D z.1.val) := hD.domRestrict.comp continuous_fst
    exact hq'.prodMk ((continuous_subtype_val.comp continuous_snd).mul hD')
  have hCinj : Injective c := by
    intro u v he
    have hX := congrArg (Prod.fst : Plane → ℝ) he
    change q u.1.val = q v.1.val at hX
    have hx := hqMono.injOn u.1.property v.1.property hX
    have hy := congrArg (Prod.snd : Plane → ℝ) he
    change u.2.val*D u.1.val = v.2.val*D v.1.val at hy
    rw [← hx] at hy
    exact Prod.ext (Subtype.ext hx) (Subtype.ext (mul_right_cancel₀ (hPos _ u.1.property).ne' hy))
  have hfcont : Continuous f := hP.comp_continuous hCcont (fun z ↦ hZW (hC z))
  have hfinj : Injective f := fun u v h ↦ hCinj (hInj (hC u) (hC v) h)
  have hfrange : range f = P '' Z := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨c z,hC z,rfl⟩
    · rintro _ ⟨z,⟨t,ht,hX,hZ⟩,rfl⟩
      let u : I := ⟨z.2/D t, div_nonneg hZ.1 (hPos _ ht).le,
        (div_le_one₀ (hPos _ ht)).mpr hZ.2⟩
      exact ⟨(⟨t,ht⟩,u),congrArg P (Prod.ext hX.symm (div_mul_cancel₀ _ (hPos _ ht).ne'))⟩
  have hqRange : q '' Icc u₀ u₁ = Icc l r := by
    rw [hq.image_Icc_of_monotoneOn hOrder hqMono.monotoneOn,hq0,hq1]
  have hqMap : MapsTo q (Icc u₀ u₁) (Icc l r) := fun t ht ↦ hqRange ▸ mem_image_of_mem q ht
  have hgcont : Continuous g :=
    hA.continuous.comp ((hθ.comp (hq.domRestrict.comp continuous_fst)).prodMk continuous_snd)
  have hginj : Injective g := by
    intro u v he
    have hPair := hA.injective he
    have hT := congrArg (Prod.fst : S¹ × I → S¹) hPair
    have hx := hθInj (hqMap u.1.property) (hqMap v.1.property) hT
    exact Prod.ext (Subtype.ext (hqMono.injOn u.1.property v.1.property hx))
      (congrArg (Prod.snd : S¹ × I → I) hPair)
  have hgrange : range g = materialAnnulusOver A (θ '' Icc l r) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t,u⟩,rfl⟩
      exact ⟨(θ (q t.val),u),⟨mem_image_of_mem θ (hqMap t.property),mem_univ _⟩,rfl⟩
    · rintro _ ⟨⟨s,u⟩,⟨⟨y,hy,rfl⟩,_⟩,rfl⟩
      obtain ⟨t,ht,rfl⟩ := hqRange.symm ▸ hy
      exact ⟨(⟨t,ht⟩,u),rfl⟩
  let : CompactSpace ↥(Icc u₀ u₁) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Ef : Rect ≃ₜ ↥(P '' Z) :=
    (hfcont.isClosedEmbedding hfinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfrange)
  let Eg : Rect ≃ₜ ↥(materialAnnulusOver A (θ '' Icc l r)) :=
    (hgcont.isClosedEmbedding hginj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgrange)
  let H := Ef.symm.trans Eg
  have hHE (w : Rect) : H (Ef w) = Eg w := by
    change Eg (Ef.symm (Ef w)) = Eg w
    rw [Ef.symm_apply_apply]
  refine ⟨H,?_,?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := Ef.surjective z
    rw [hHE]
    change p (A (θ (q w.1.val),w.2)) =
      complexToSchoenfliesPlane (P (q w.1.val,w.2.val*D w.1.val))
    exact hRead w.1.val w.1.property w.2
  · intro z t ht u
    let w : Rect := (⟨t,ht⟩,u)
    constructor
    · intro h
      have he : z = Ef w := Subtype.ext h
      rw [he,hHE]
      rfl
    · intro h
      have he : H z = Eg w := Subtype.ext h
      have h' : z = Ef w := H.injective (he.trans (hHE w).symm)
      exact congrArg Subtype.val h'

/-- Construct the panel identification through the signed chart used by
the actual polygon. The positive-height formula is read through the
material collar, and the zero-height formula uses its original phase
visit even when the signed planar chart itself is unavailable there. -/
public theorem exists_materialPanel_projectionHomeomorph_of_signed_depth
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (A : S¹ × I → X) (hA : IsClosedEmbedding A) (p : X → Q)
    (e : OpenPartialHomeomorph Q (S¹ × ℝ)) {a η : ℝ}
    (hη : 0 < η) (hTarget : e.target = (univ : Set S¹) ×ˢ Ioo (a-1) a)
    (g : S¹ → ℝ)
    (hAPos : ∀ (v : S¹) (u : I), 0 < u →
      p (A (v,u)) = e.symm (v,a-u.val*(a-g v)))
    {l r : ℝ} (θ : ℝ → S¹) (hθ : Continuous θ) (hθInj : InjOn θ (Icc l r))
    {u₀ u₁ : ℝ} (hOrder : u₀ ≤ u₁)
    {q D : ℝ → ℝ} (hq : ContinuousOn q (Icc u₀ u₁)) (hD : ContinuousOn D (Icc u₀ u₁))
    (hqMono : StrictMonoOn q (Icc u₀ u₁)) (hq0 : q u₀ = l) (hq1 : q u₁ = r)
    (hDepth : ∀ t ∈ Icc u₀ u₁, 0 < D t ∧ D t < η ∧ D t = η*(a-g (θ (q t))))
    (P : Plane → ℂ) {W : Set Plane} (hP : ContinuousOn P W)
    (hZero : ∀ x ∈ Icc l r, p (A (θ x,0)) = complexToSchoenfliesPlane (P (x,0)))
    (hForward : ∀ x ∈ Icc l r, ∀ s : ℝ, (θ x,a-s/η) ∈ e.target →
      complexToSchoenfliesPlane (P (x,s)) = e.symm (θ x,a-s/η)) :
    let Z : Set Plane := {z | ∃ t ∈ Icc u₀ u₁, z.1 = q t ∧ z.2 ∈ Icc 0 (D t)}
    Z ⊆ W → InjOn P Z →
    ∃ H : ↥(P '' Z) ≃ₜ ↥(materialAnnulusOver A (θ '' Icc l r)),
      (∀ z, p (H z).val = complexToSchoenfliesPlane z.val) ∧
      ∀ (z : ↥(P '' Z)) t, t ∈ Icc u₀ u₁ → ∀ u : I,
        z.val = P (q t,u.val*D t) ↔ (H z).val = A (θ (q t),u) := by
  intro Z hZW hI
  have hqRange : q '' Icc u₀ u₁ = Icc l r := by
    rw [hq.image_Icc_of_monotoneOn hOrder hqMono.monotoneOn,hq0,hq1]
  refine exists_materialPanel_projectionHomeomorph A hA p θ hθ hθInj hOrder hq hD hqMono hq0 hq1
    (fun t ht ↦ (hDepth t ht).1) P hP hZW hI (fun t ht u ↦ ?_)
  have hQt : q t ∈ Icc l r := hqRange ▸ mem_image_of_mem q ht
  rcases u.property.1.eq_or_lt with hzero | hpos
  · have hu0 : u = 0 := Subtype.ext hzero.symm
    subst u
    change p (A (θ (q t),0)) = complexToSchoenfliesPlane (P (q t,0*D t))
    simpa only [zero_mul] using hZero (q t) hQt
  · let s := u.val*D t
    have hs0 : 0 < s := mul_pos hpos (hDepth t ht).1
    have hsη : s < η :=
      (mul_le_of_le_one_left (hDepth t ht).1.le u.property.2).trans_lt (hDepth t ht).2.1
    have hTarget' : (θ (q t),a-s/η) ∈ e.target := by
      rw [hTarget]
      refine ⟨mem_univ _,?_,?_⟩
      · have h := (div_lt_one hη).mpr hsη
        change a-1 < a-s/η
        linarith
      · exact sub_lt_self _ (div_pos hs0 hη)
    have hDeta : s/η = u.val*(a-g (θ (q t))) := by
      change (u.val*D t)/η = _
      rw [(hDepth t ht).2.2]
      field_simp
    rw [hAPos _ _ hpos,← hDeta,← hForward _ hQt _ hTarget']


end LeanGeometry.Ilmanen1995
