module

public import LeanGeometry.Ilmanen1995.MaterialPrefixStepShoreLabels
public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinementComposition
public import LeanGeometry.Ilmanen1995.MaterialClosedShoreOccurrenceReadout
public import LeanGeometry.Ilmanen1995.RegularBallCanonicalRetainedBoundary

/-! # Actual retained shore comparisons across one material cut -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Filter Function Set Topology

local notation "I" => unitInterval

variable {M J : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (α : J → ℝ → M)
  {marks : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)
  (k : Fin (F.cuts f).length)

local notation "A" => F.prefixFace f k.val
local notation "B" => F.prefixFace f (k.val + 1)
local notation "C" => F.finalFace f
local notation "Shore" => F.RefinedBoundaryOpenShore α p f
local notation "edge" => fun s : Shore ↦ Sigma.fst s
local notation "Old" => F.RetainedBoundaryShore (fun _ ↦ k.val) edge
local notation "keep" => F.retainedBoundaryShoreStepEmbedding f α p k.val
set_option quotPrecheck false in
local notation "Cut" => F.path ⟨f,k⟩ '' (I : Set ℝ)

variable
  (L : F.RefinedBoundaryOpenShore α p f → unitInterval → ↥(MaterialCutOpen.boundary (F.finalFace f)))
  (hRead : ∀ s t, (L s t).val.project.val = periodicGraphEdgePath (Sum.elim α F.path) p s.1 t.val)
  (hAB : ∀ x : ↥(closure (F.prefixFace f (k.val+1))), ∃ ι : Type,
    Nonempty (MaterialCenteredBankFamily (F.prefixFace f k.val) x.val ι))
  (hAC : ∀ x : ↥(closure (F.finalFace f)), ∃ ι : Type,
    Nonempty (MaterialCenteredBankFamily (F.prefixFace f k.val) x.val ι))
  (hBC : ∀ x : ↥(closure (F.finalFace f)), ∃ ι : Type,
    Nonempty (MaterialCenteredBankFamily (F.prefixFace f (k.val+1)) x.val ι))
  (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f k.val) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier (fun _ ↦ k.val)))
  (Q : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (k.val+1)) (F.finalFace f)
    ((⋃ i, α i '' Icc (0 : ℝ) 1) ∪ F.prefixSlitCarrier (fun _ ↦ (k.val+1))))
  (hP : ∀ w, (P.map w).val = MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f k.val) hAC w.val.val)
  (hQ : ∀ w, (Q.map w).val =
    MaterialCutOpen.forgetCuts (F.finalFace_subset_prefixFace f (k.val+1)) hBC w.val.val)

local notation "R₀" => F.retainedBoundaryShoreLift f (fun _ ↦ k.val) α data P edge L hRead
local notation "R₁" => F.retainedBoundaryShoreLift f (fun _ ↦ (k.val+1)) α data Q edge L hRead
local notation "q" => MaterialCutOpen.forgetCuts (F.prefixFace_mono f (Nat.le_succ k.val)) hAB

include hP hQ in
/-- The normalized lift of every retained old shore is compatible with
the actual one-step forget-cuts map on the entire closed interval. -/
public theorem forgetCuts_retainedBoundaryShoreLift_step (s : Old) (t : I) :
    q (R₁ (keep s) t).val = (R₀ s t).val := by
  change q (Q.map _).val = (P.map _).val
  rw [hQ,hP]
  exact MaterialCutOpen.forgetCuts_comp_apply _ _ hAB hBC hAC (L s.val t).val

include hP hQ in
/-- The same one-step compatibility applies to a single endpoint flag. -/
public theorem forgetCuts_retainedBoundaryEndpoint_step (s : Old × Bool) :
    q (materialShoreEndpointAt R₁ (keep s.1,s.2)).val =
      (materialShoreEndpointAt R₀ s).val :=
  F.forgetCuts_retainedBoundaryShoreLift_step f α data k L hRead hAB hAC hBC P Q hP hQ s.1
    (if s.2 then 1 else 0)

include hAB hP hQ in
/-- Inserting the new slit preserves the old endpoint pairing away from its
closed material trace. The comparison uses actual side germs. -/
public theorem retainedBoundaryEndpoint_step_eq_iff_of_away (s t : Old × Bool)
    (hAway : (materialShoreEndpointAt R₀ s).val.project.val ∉ Cut) :
    materialShoreEndpointAt R₁ (keep s.1,s.2) = materialShoreEndpointAt R₁ (keep t.1,t.2) ↔
      materialShoreEndpointAt R₀ s = materialShoreEndpointAt R₀ t := by
  let x := (materialShoreEndpointAt R₁ (keep s.1,s.2)).val
  let y := (materialShoreEndpointAt R₁ (keep t.1,t.2)).val
  have hx := F.forgetCuts_retainedBoundaryEndpoint_step f α data k L hRead hAB hAC hBC P Q hP hQ s
  have hy := F.forgetCuts_retainedBoundaryEndpoint_step f α data k L hRead hAB hAC hBC P Q hP hQ t
  have hProj : x.project.val = (materialShoreEndpointAt R₀ s).val.project.val := by
    exact (MaterialCutOpen.forgetCuts_project_val _ hAB x).symm.trans
      (congrArg (fun u : MaterialCutOpen A ↦ u.project.val) hx)
  have hLocal : A =ᶠ[𝓝 x.project.val] B := by
    have hClosed : IsClosed Cut := by
      rw [image_eq_range]
      exact (F.embedding f k).isClosed_range
    filter_upwards [hClosed.isOpen_compl.mem_nhds (hProj.symm ▸ hAway)] with z hz
    rw [F.prefixFace_succ_eq_sdiff f k]
    apply propext
    change z ∈ A ↔ z ∈ A \ Cut
    simp [show z ∉ Cut from hz]
  have hEq := MaterialCutOpen.forgetCuts_eq_iff_of_eventuallyEq
    (F.prefixFace_mono f (Nat.le_succ k.val)) hAB x y hLocal
  rw [hx,hy] at hEq
  exact ⟨fun h ↦ Subtype.ext (hEq.mpr (congrArg Subtype.val h)),
    fun h ↦ Subtype.ext (hEq.mp (congrArg Subtype.val h))⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
