module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary

/-! # Continuity of side lifts and their endpoint limits -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Filter Function Set Topology
open scoped Topology

variable {M T : Type*} [TopologicalSpace M] {A : Set M}

private theorem isOn_centered_bank_self {x : M} {ι : Type}
    (B : MaterialCenteredBankFamily A x ι) (i : ι) :
    (MaterialBankGerm.ofBank B i).IsOn (B.banks.bank i) :=
  (MaterialBankGerm.isOn_ofBank_iff B i).mpr (Filter.Eventually.of_forall fun _ h ↦ h)

/-- A lift tends to the point labeled by an actual bank if and only if its
material projection tends to the physical endpoint and it eventually stays
on that shore. This applies to arbitrary filters, including the two
one-sided parameter filters of oriented edges. -/
public theorem tendsto_centered_bank_iff {l : Filter T} {u : T → MaterialCutOpen A}
    (x : ↥(closure A)) {ι : Type} (B : MaterialCenteredBankFamily A x.val ι) (i : ι) :
    Tendsto u l (𝓝 (⟨x,MaterialBankGerm.ofBank B i⟩ : MaterialCutOpen A)) ↔
      Tendsto (project ∘ u) l (𝓝 x) ∧ ∀ᶠ t in l, (u t).side.IsOn (B.banks.bank i) := by
  let c : MaterialCutOpen A := ⟨x,MaterialBankGerm.ofBank B i⟩
  let L := lift (A := A) B.banks.window (B.banks.bank i)
  have hL : IsOpen L := isOpen_lift B.banks.isOpen_window (B.banks.open_bank i)
  have hcL : c ∈ L := ⟨B.banks.mem_window,isOn_centered_bank_self B i⟩
  constructor
  · intro h
    refine ⟨(continuous_project.continuousAt.tendsto (x := c)).comp h,?_⟩
    exact (h.eventually (hL.mem_nhds hcL)).mono (fun t ht ↦ ht.2)
  · rintro ⟨hProj,hOn⟩
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨W,S,hW,hS,hcWS,hSub⟩ := isOpen_iff_lifts.mp isOpen_interior c
      (mem_interior_iff_mem_nhds.mpr hU)
    have hE := (MaterialBankGerm.isOn_ofBank_iff B i).mp hcWS.2
    obtain ⟨V,hVle,hV,hxV⟩ := eventually_nhds_iff.mp hE
    have hN : IsOpen (Subtype.val ⁻¹' (V ∩ W) : Set ↥(closure A)) :=
      (hV.inter hW).preimage continuous_subtype_val
    have hxN : x ∈ (Subtype.val ⁻¹' (V ∩ W) : Set ↥(closure A)) := ⟨hxV,hcWS.1⟩
    have hNear := hProj.eventually (hN.mem_nhds hxN)
    filter_upwards [hNear,hOn] with t ht hs
    have ht' : (u t).project.val ∈ V ∩ W := ht
    have hInt := (MaterialBankGerm.isOn_inter_nhds_iff (hV.mem_nhds ht'.1)).mpr hs
    have hu : u t ∈ interior U := hSub ⟨ht'.2,MaterialBankGerm.isOn_mono hInt
      (fun z hz ↦ hVle z hz.2 hz.1)⟩
    exact (show u t ∈ U from interior_subset hu)

/-- The shore test at a path endpoint. A proven material endpoint and
eventual membership in the actual endpoint bank determine the whole
one-sided limit in the cut-open space. -/
public theorem tendsto_of_eventually_on_centered_bank {l : Filter T} {u : T → MaterialCutOpen A}
    (x : ↥(closure A)) {ι : Type} (B : MaterialCenteredBankFamily A x.val ι) (i : ι)
    (hProj : Tendsto (project ∘ u) l (𝓝 x))
    (hOn : ∀ᶠ t in l, (u t).side.IsOn (B.banks.bank i)) :
    Tendsto u l (𝓝 (⟨x,MaterialBankGerm.ofBank B i⟩ : MaterialCutOpen A)) :=
  (tendsto_centered_bank_iff x B i).mpr ⟨hProj,hOn⟩

/-- Membership in a fixed physical shore near an endpoint implies
membership in the endpoint bank when that shore is contained in the bank
on an open common window. -/
public theorem eventually_isOn_bank_of_trace {l : Filter T} {u : T → MaterialCutOpen A}
    (x : ↥(closure A)) {ι : Type} (B : MaterialCenteredBankFamily A x.val ι) (i : ι)
    {S V : Set M} (hV : IsOpen V) (hxV : x.val ∈ V)
    (hTrace : S ∩ V ⊆ B.banks.bank i)
    (hProj : Tendsto (project ∘ u) l (𝓝 x))
    (hOn : ∀ᶠ t in l, (u t).side.IsOn S) :
    ∀ᶠ t in l, (u t).side.IsOn (B.banks.bank i) := by
  have hV' : IsOpen (Subtype.val ⁻¹' V : Set ↥(closure A)) :=
    hV.preimage continuous_subtype_val
  have hNear : ∀ᶠ t in l, (u t).project.val ∈ V :=
    hProj.eventually (hV'.mem_nhds hxV)
  filter_upwards [hNear,hOn] with t ht hs
  exact MaterialBankGerm.isOn_mono
    ((MaterialBankGerm.isOn_inter_nhds_iff (hV.mem_nhds ht)).mpr hs) hTrace

/-- On a connected parameter arc, a continuous lift whose projection
stays in one material window keeps the same actual local bank throughout
the arc. The other bank lifts give an open complement in that window. -/
public theorem isOn_bank_of_preconnected_lift {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {u : P → MaterialCutOpen A} (hu : Continuous u)
    {x : M} {ι : Type*} (B : MaterialFaceLocalBanks A x ι) (i : ι)
    (hW : ∀ t, (u t).project.val ∈ B.window) (t₀ : P)
    (h₀ : (u t₀).side.IsOn (B.bank i)) :
    ∀ t, (u t).side.IsOn (B.bank i) := by
  let L := u ⁻¹' lift B.window (B.bank i)
  let R := ⋃ j : {j : ι // j ≠ i}, u ⁻¹' lift B.window (B.bank j.val)
  have hL : IsOpen L := (isOpen_lift B.isOpen_window (B.open_bank i)).preimage hu
  have hR : IsOpen R := isOpen_iUnion fun j ↦
    (isOpen_lift B.isOpen_window (B.open_bank j.val)).preimage hu
  have hLR : Lᶜ = R := by
    ext t
    constructor
    · intro hNot
      obtain ⟨j,hj,_⟩ := (u t).side.existsUnique_isOn_bank B (hW t)
      have hji : j ≠ i := fun h ↦ hNot ⟨hW t,h ▸ hj⟩
      exact mem_iUnion.mpr ⟨⟨j,hji⟩,hW t,hj⟩
    · intro hRight hLeft
      obtain ⟨j,hj⟩ := mem_iUnion.mp hRight
      obtain ⟨k,_,hk⟩ := (u t).side.existsUnique_isOn_bank B (hW t)
      exact j.property ((hk j.val hj.2).trans (hk i hLeft.2).symm)
  have hC : IsClosed L := isOpen_compl_iff.mp (hLR.symm ▸ hR)
  have hAll : L = univ := IsClopen.eq_univ ⟨hC,hL⟩ ⟨t₀,hW t₀,h₀⟩
  intro t
  have ht : t ∈ L := hAll.symm ▸ mem_univ t
  exact ht.2

/-- A single actual fiber over every point of a continuous physical path
gives a continuous lift for a closed material projection. -/
public theorem continuous_of_unique_project {P : Type*} [TopologicalSpace P]
    {g : P → ↥(closure A)} (hg : Continuous g) (L : P → MaterialCutOpen A)
    (hL : ∀ t, (L t).project = g t)
    (hUniq : ∀ t q, q.project = g t → q = L t)
    (hClosed : IsClosedMap (project : MaterialCutOpen A → ↥(closure A))) :
    Continuous L := by
  rw [continuous_def]
  intro V hV
  have hSet : L ⁻¹' V = g ⁻¹' kernImage project V := by
    ext t
    change L t ∈ V ↔ ∀ q, q.project = g t → q ∈ V
    exact ⟨fun ht q hq ↦ (hUniq t q hq).symm ▸ ht,fun h ↦ h _ (hL t)⟩
  rw [hSet]
  exact ((isClosedMap_iff_kernImage.mp hClosed) hV).preimage hg

/-- Continuous material paths cannot switch actual banks while staying in
one lifted shore and having a unique point there over each parameter. -/
public theorem continuous_of_unique_project_on_bank {P : Type*} [TopologicalSpace P]
    {g : P → ↥(closure A)} (hg : Continuous g) (L : P → MaterialCutOpen A)
    (hL : ∀ t, (L t).project = g t)
    {x : M} {ι : Type*} (B : MaterialFaceLocalBanks A x ι) (i : ι)
    (hOn : ∀ t, L t ∈ lift B.window (B.bank i))
    (hUnique : ∀ t q, q.project = g t → q ∈ lift B.window (B.bank i) → q = L t)
    (hClosed : IsClosedMap (project : MaterialCutOpen A → ↥(closure A))) :
    Continuous L := by
  let R := ⋃ j : {j : ι // j ≠ i}, lift (A := A) B.window (B.bank j.val)
  have hOpenR : IsOpen R := isOpen_iUnion fun j ↦ isOpen_lift B.isOpen_window (B.open_bank j.val)
  have hNo (t : P) : L t ∉ R := by
    intro hr
    obtain ⟨j,hj⟩ := mem_iUnion.mp hr
    obtain ⟨k,_,hk⟩ := (L t).side.existsUnique_isOn_bank B (hOn t).1
    exact j.property ((hk j.val hj.2).trans (hk i (hOn t).2).symm)
  rw [continuous_def]
  intro V hV
  have hSet : L ⁻¹' V = g ⁻¹' kernImage project (V ∪ R) := by
    ext t
    change L t ∈ V ↔ ∀ q, q.project = g t → q ∈ V ∪ R
    constructor
    · intro ht q hq
      have hw : q.project.val ∈ B.window := (congrArg Subtype.val hq).symm ▸
        ((congrArg Subtype.val (hL t)) ▸ (hOn t).1)
      obtain ⟨j,hj,_⟩ := q.side.existsUnique_isOn_bank B hw
      by_cases hji : j = i
      · exact Or.inl ((hUnique t q hq ⟨hw,hji ▸ hj⟩).symm ▸ ht)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩,hw,hj⟩)
    · intro ht
      exact (ht (L t) (hL t)).resolve_right (hNo t)
  rw [hSet]
  exact ((isClosedMap_iff_kernImage.mp hClosed) (hV.union hOpenR)).preimage hg

end LeanGeometry.Ilmanen1995.MaterialCutOpen
