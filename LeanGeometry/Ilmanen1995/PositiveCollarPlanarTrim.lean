module

public import LeanGeometry.Ilmanen1995.PositiveCollarBand
public import LeanGeometry.Ilmanen1995.InwardProjectedSeparation

/-! # A signed collar band around the literal separating frontier of a trim -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology Schoenflies
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)
local notation "Plane" => Schoenflies.Plane

/-- Trimming an actual material collar at an interior height supplies a
signed band and the very same compact planar realization. The band phase
agrees pointwise with the original zero section transported to the trim. -/
public theorem exists_separating_positive_collar_band
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {V : Set X} (hV : IsOpen V) (p : X → ℂ) (hp : Continuous p)
    (hP : IsOpenEmbedding (fun x : V ↦ p x.val))
    (hBoundary : MapsTo p Vᶜ (p '' V)ᶜ) (hInt : IsConnected V)
    (hExt : IsConnected (p '' V)ᶜ)
    (c : S¹ × I → X) (hC : IsClosedEmbedding c)
    (hZero : range (fun b ↦ c (b,0)) = Vᶜ)
    (hOpen : IsOpen (c '' ((univ : Set S¹) ×ˢ Iio (1 : I))))
    (hPos : ∀ b t, 0 < t → c (b,t) ∈ V) {a : I} (ha : 0 < a) (ha₁ : a < 1) :
    let E := complexToSchoenfliesPlane
    let K := (E ∘ p) '' (V \ c '' ((univ : Set S¹) ×ˢ Iio a))
    ∃ e : OpenPartialHomeomorph Plane (S¹ × ℝ),
      e.target = (univ : Set S¹) ×ˢ Ioo (a.val-1) a.val ∧
      (∀ z ∈ e.target, e.symm z = E (p (c (z.1,collarBandDepth a z.2)))) ∧
      let Γ := range (fun b : S¹ ↦ e.symm (b,0))
      IsSeparating Γ ∧ K = closure (inside Γ) ∧
      Γ = frontier K ∧
      e.symm '' ((univ : Set S¹) ×ˢ Ioo (a.val-1) 0) ⊆ inside Γ ∧
      ∃ q : X ≃ₜ K, ∀ b, (q (c (b,0))).val = e.symm (b,0) := by
  intro E K
  let D := E.toHomeomorph
  let K₀ := p '' (V \ c '' ((univ : Set S¹) ×ˢ Iio a))
  have hK : K = D '' K₀ := image_comp D p _
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨e,hT,hRead,hRim,hSide⟩ :=
    exists_positive_collar_band_of_trim hV p hp hP c hC hZero hOpen hPos ha ha₁
  obtain ⟨hCompact,_,hReg,hIntK,hExtK,J,hJ,_,_⟩ :=
    exists_compact_realization_of_inward_collar p hp hP rfl hBoundary hInt hExt c
      hC.continuous hC.injective hZero hOpen ha ha₁
  let e' := D.symm.transOpenPartialHomeomorph e
  have hT' : e'.target = (univ : Set S¹) ×ˢ Ioo (a.val-1) a.val := by
    rw [show e'.target = e.target from D.symm.transOpenPartialHomeomorph_target _]
    exact hT
  have hRead' (z : S¹ × ℝ) (hz : z ∈ e'.target) :
      e'.symm z = E (p (c (z.1,collarBandDepth a z.2))) := by
    change D (e.symm z) = _
    rw [hRead _ (hT.symm ▸ hT' ▸ hz)]
    rfl
  have h0 (b : S¹) : (b,(0 : ℝ)) ∈ e'.target := by
    rw [hT']
    exact ⟨mem_univ _,sub_neg.mpr ha₁,ha⟩
  have hz : collarBandDepth a 0 = a :=
    Subtype.ext ((collarBandDepth_val ⟨sub_neg.mpr ha₁,ha⟩).trans (sub_zero _))
  let γ (b : S¹) := e.symm (b,0)
  have hγRead (b : S¹) : γ b = p (c (b,a)) := by
    change e.symm (b,0) = _
    rw [hRead _ (hT.symm ▸ hT' ▸ h0 b),hz]
  have hpI : InjOn p V := fun x hx y hy he ↦
    congrArg Subtype.val (hP.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  have hγ : IsClosedEmbedding γ := by
    simp_rw [show γ = (fun b ↦ p (c (b,a))) from funext hγRead]
    exact (hp.comp (hC.continuous.comp (continuous_id.prodMk continuous_const))).isClosedEmbedding
      (fun b b' he ↦ congrArg Prod.fst (hC.injective (hpI (hPos b a ha) (hPos b' a ha) he)))
  obtain ⟨hSep,hInside,_⟩ := complex_projected_frontier_isSeparating
    hCompact hReg hIntK hExtK (show 0 < (1 : ℝ) from zero_lt_one) γ hγ hRim
  let Γ := range (fun b : S¹ ↦ e'.symm (b,0))
  have hΓ : Γ = D '' range γ := show range (D ∘ γ) = _ from range_comp _ _
  have hΓFr : Γ = frontier K := by rw [hΓ,hRim,D.image_frontier,← hK]
  have hClosed : K = closure (inside Γ) := calc
    K = D '' K₀ := hK
    _ = D '' closure (interior K₀) := congrArg (fun q ↦ D '' q) hReg
    _ = closure (D '' interior K₀) := D.image_closure _
    _ = closure (inside Γ) := congrArg closure ((hΓ ▸ hInside).symm)
  have hSide' : e'.symm '' ((univ : Set S¹) ×ˢ Ioo (a.val-1) 0) ⊆ inside Γ := by
    rw [hΓ,hInside]
    rintro _ ⟨z,hz',rfl⟩
    change D (e.symm z) ∈ D '' interior K₀
    exact mem_image_of_mem _ (hSide ⟨z,hz',rfl⟩)
  have hSepΓ : IsSeparating Γ := by
    rw [hΓ]
    exact hSep
  refine ⟨e',hT',hRead',hSepΓ,hClosed,hΓFr,hSide',?_⟩
  let j := J.trans ((D.image K₀).trans (Homeomorph.setCongr hK.symm))
  refine ⟨j,fun b ↦ ?_⟩
  change D (J (c (b,0))).val = e'.symm (b,0)
  rw [hJ,hRead' _ (h0 b),hz]
  rfl

end LeanGeometry.Ilmanen1995
