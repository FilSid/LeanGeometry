module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFreeSheets
import LeanGeometry.Analysis.IntegralPreimageCover
import LeanGeometry.Bridges.Kahler.FiniteLinearIntegral

/-! # Local change of variables on a finite chart overlap -/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA MulAction MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)

variable {x' : hw.circleLevel u hgen t} (D : hw.CircleQuotientChart u hgen t x')

local notation "Q" => (orbitRel.Quotient Circle (hw.circleLevel u hgen t))

open Filter
open scoped Topology

local notation "G" => (stabilizer Circle x'.val)

/-- Divide the integral over all lifts by the chart group order, assuming
local change of variables on one sheet and invariance of the densities.
The comparison takes place over the free part of the common image. -/
theorem inv_card_smul_integral_eq_of_local_change {f g : E → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₀ : ∀ z, z ∉ ((C.U : Set E) ∩ C.proj ⁻¹' D.V) → f z = 0)
    (hg₀ : ∀ z, z ∉ ((D.U : Set E) ∩ D.proj ⁻¹' C.V) → g z = 0)
    (hfρ : ∀ h : H, ∀ z ∈ ((C.U : Set E) ∩ C.proj ⁻¹' D.V),
      f z = |((C.ρ h).restrictScalars ℝ).det| • f (C.ρ h z))
    (hgρ : ∀ h : G, ∀ z ∈ ((D.U : Set E) ∩ D.proj ⁻¹' C.V),
      g z = |((D.ρ h).restrictScalars ℝ).det| • g (D.ρ h z))
    (hchange : ∀ z ∈ C.U, ∀ y ∈ D.U, C.proj z = D.proj y →
      orbitStabilizer (C.proj z) = ⊥ →
      ∃ (A : E → E) (N : Set E), A z = y ∧ ContinuousAt A z ∧ N ∈ 𝓝 z ∧
        (∀ p ∈ N, C.proj p = D.proj (A p)) ∧
        ∀ S ⊆ N, MeasurableSet S → InjOn A S →
          (∫ p in S, f p) = ∫ q in A '' S, g q) :
    (Nat.card H : ℝ)⁻¹ • (∫ z, f z) = (Nat.card G : ℝ)⁻¹ • ∫ y, g y := by
  let := C.finite
  let := D.finite
  rw [← C.setIntegral_freeOverlap_eq D hf₀, ← D.setIntegral_freeOverlap_eq C hg₀,
    D.freeOverlap_comm C, ← integral_smul, ← integral_smul]
  refine setIntegral_inter_preimage_eq_of_locally (C.isLindelof_freeOverlap D)
    C.isOpen_U D.isOpen_U C.continuousOn_proj D.continuousOn_proj
    (hf.smul _) (hg.smul _) ?_
  intro b hb
  have hbC : b ∈ C.proj '' (C.U : Set E) := C.image_proj.symm ▸ hb.1.1
  have hbD : b ∈ D.proj '' (D.U : Set E) := D.image_proj.symm ▸ hb.1.2
  obtain ⟨z, hz, rfl⟩ := hbC
  obtain ⟨y, hy, he⟩ := hbD
  obtain ⟨U, ho, hzu, hu, hc, hi, hc'⟩ :=
    C.exists_disjoint_translates_of_orbitStabilizer_eq_bot hz hb.2
  obtain ⟨V, hv, hyv, hvu, hd, hj, hd'⟩ :=
    D.exists_disjoint_translates_of_orbitStabilizer_eq_bot hy (he.symm ▸ hb.2)
  obtain ⟨A, N, hA, ha, hn, heq, hchg⟩ := hchange z hz y hy he.symm hb.2
  have hm : A ⁻¹' V ∈ 𝓝 z := ha (hv.mem_nhds (hA.symm ▸ hyv))
  have hp := (C.continuousOn_proj.continuousAt (C.isOpen_U.mem_nhds hz))
    ((C.isOpen_freeOverlap D).mem_nhds hb)
  obtain ⟨W, hw, hw₀, hwz⟩ := mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hzu) (inter_mem hm (inter_mem hn hp)))
  have hwU : W ⊆ U := fun _ h ↦ (hw h).1
  have hwV : MapsTo A W V := fun _ h ↦ (hw h).2.1
  have hwN : W ⊆ N := fun _ h ↦ (hw h).2.2.1
  have hwB : MapsTo C.proj W (C.freeOverlap D) := fun _ h ↦ (hw h).2.2.2
  have hwP : IsOpen (C.proj '' W) := by
    have hmap : IsOpenMap (W.domRestrict C.proj) :=
      C.isOpenMap_proj.comp (hw₀.isOpenMap_inclusion (hwU.trans hu))
    rw [← Set.range_domRestrict]
    exact hmap.isOpen_range
  refine ⟨_, hwP, mem_image_of_mem _ hwz, hwB.image_subset, ?_⟩
  intro O hO
  let S := W \ C.proj ⁻¹' O
  have hsW : S ⊆ W := sdiff_subset
  have hsU := hsW.trans hwU
  have hsV : A '' S ⊆ V := (hwV.mono_left hsW).image_subset
  have hs : MeasurableSet S := by
    have hh := (C.continuousOn_proj.mono (hwU.trans hu)).isOpen_inter_preimage hw₀ hO
    have hws : S = W \ (W ∩ C.proj ⁻¹' O) := by
      unfold S
      exact Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, fun he ↦ h.2 he.2⟩,
        fun h ↦ ⟨h.1, fun he ↦ h.2 ⟨h.1, he⟩⟩⟩
    rw [hws]
    exact hw₀.measurableSet.diff hh.measurableSet
  have hiA : InjOn A S := by
    intro p hp' q hq' he'
    apply hi (hsU hp') (hsU hq')
    rw [heq _ (hwN (hsW hp')), heq _ (hwN (hsW hq')), he']
  have heS : C.proj '' S = (C.proj '' W) \ O := image_sdiff_preimage
  have heT : D.proj '' (A '' S) = C.proj '' S := by
    rw [image_image]
    exact image_congr fun p hp' ↦ (heq _ (hwN (hsW hp'))).symm
  have hs' : MeasurableSet (A '' S) := by
    have hr : A '' S = (V ∩ D.proj ⁻¹' (C.proj '' W)) \ (V ∩ D.proj ⁻¹' O) := by
      ext q
      constructor
      · intro hq
        have hp' : D.proj q ∈ (C.proj '' W) \ O := by
          rw [← heS, ← heT]
          exact mem_image_of_mem _ hq
        exact ⟨⟨hsV hq, hp'.1⟩, fun h ↦ hp'.2 h.2⟩
      · rintro ⟨⟨hq, hb'⟩, hn'⟩
        have hh : D.proj q ∈ (C.proj '' W) \ O := ⟨hb', fun h ↦ hn' ⟨hq, h⟩⟩
        rw [← heS, ← heT] at hh
        obtain ⟨p, hp', h⟩ := hh
        exact hj (hsV hp') hq h ▸ hp'
    rw [hr]
    exact ((D.continuousOn_proj.mono hvu).isOpen_inter_preimage hv hwP).measurableSet.diff
      ((D.continuousOn_proj.mono hvu).isOpen_inter_preimage hv hO).measurableSet
  have hS' : ∀ z ∈ S, z ∈ (C.U : Set E) ∩ C.proj ⁻¹' D.V :=
    fun _ h ↦ ⟨hu (hsU h), (hwB (hsW h)).1.2⟩
  have hT' : ∀ z ∈ A '' S, z ∈ (D.U : Set E) ∩ D.proj ⁻¹' C.V := by
    rintro _ ⟨z, hz', rfl⟩
    refine ⟨hvu (hwV (hsW hz')), ?_⟩
    change D.proj (A z) ∈ C.V
    rw [← heq _ (hwN (hsW hz'))]
    exact (hwB (hsW hz')).1.1
  rw [integral_smul, integral_smul, ← heS, hc' _ hsU, ← heT, hd' _ hsV]
  rw [inv_card_smul_setIntegral_iUnion_image C.ρ hs
      (fun _ _ h ↦ (hc h).mono (image_mono hsU) (image_mono hsU)) hf
      (fun h z hz' ↦ hfρ h z (hS' z hz')),
    inv_card_smul_setIntegral_iUnion_image D.ρ hs'
      (fun _ _ h ↦ (hd h).mono (image_mono hsV) (image_mono hsV)) hg
      (fun h z hz' ↦ hgρ h z (hT' z hz'))]
  exact hchg _ (hsW.trans hwN) hs hiA

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
