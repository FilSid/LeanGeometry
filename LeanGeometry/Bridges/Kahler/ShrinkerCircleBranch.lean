module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleQuotientChart
public import LeanGeometry.Geometry.Complex.LinearSliceOrbit

/-! # Generic stabilizers in a Hamiltonian circle reduction

Each reflecting hyperplane in a transverse linear chart determines a local branch
in the orbit space. Its generic isotropy subgroup is independent of the slice
whenever the branch images agree. This gives the local order and the rational
coefficient in Sun–Zhang (3.3).
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

namespace CircleQuotientChart

variable {hw u hgen t x} (C : hw.CircleQuotientChart u hgen t x)

/-- Projection from the transverse parameter to the orbit of the level representative. -/
@[expose] noncomputable def proj (z : E) : Q :=
  Quotient.mk (orbitRel Circle L) (C.σ z)

theorem continuousOn_proj : ContinuousOn C.proj C.U :=
  continuous_quot_mk.continuousOn.comp C.continuousOn (mapsTo_univ _ _)

theorem isOpenMap_proj : IsOpenMap ((C.U : Set E).domRestrict C.proj) := by
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  let hc : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction C.ρ
  have he : (C.U : Set E).domRestrict C.proj =
      Subtype.val ∘ C.e ∘ Quotient.mk (orbitRel H C.U) :=
    funext fun z ↦ (C.e_apply z).symm
  rw [he]
  exact C.isOpen_V.isOpenMap_subtype_val.comp
    (C.e.isOpenMap.comp isOpenQuotientMap_quotientMk.isOpenMap)

theorem image_proj : C.proj '' (C.U : Set E) = C.V := by
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := (C.e (Quotient.mk (orbitRel H C.U) ⟨z, hz⟩)).property
    rw [C.e_apply] at h
    exact h
  · intro hq
    obtain ⟨w, hw⟩ := C.e.surjective ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := Quotient.exists_rep w
    exact ⟨z.val, z.property, (C.e_apply z).symm.trans (congrArg Subtype.val hw)⟩

theorem orbitStabilizer_proj {z : E} (hz : z ∈ C.U) :
    orbitStabilizer (C.proj z) =
      ((ContRepresentation.toRepresentation ℂ H E C.ρ).stabilizer z).map (H).subtype := by
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  rw [proj, orbitStabilizer_mk, C.stabilizer_eq _ hz,
    stabilizer_eq_of_linearSliceAction C.ρ (fun _ _ ↦ rfl)]

/-- Image of a transverse subspace in the reduction. -/
@[expose] noncomputable def branch (D : Submodule ℂ E) : Set Q :=
  C.proj '' ((C.U : Set E) ∩ D)

theorem center_mem_branch (D : Submodule ℂ E) :
    Quotient.mk (orbitRel Circle L) x ∈ C.branch D :=
  ⟨0, ⟨C.zero_mem_U, D.zero_mem⟩, by rw [proj, C.σ_zero]⟩

/-- A fixed subspace maps to exactly the locus of orbits fixed by the
corresponding circle element, in the chart. -/
theorem branch_fixedSubmodule (g : H) :
    C.branch (C.ρ g).toLinearMap.fixedSubmodule =
      C.V ∩ {q | g.val ∈ orbitStabilizer q} := by
  rw [← C.image_proj]
  ext q
  constructor
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
    refine ⟨⟨_, hz, rfl⟩, ?_⟩
    rw [mem_ofPred_eq, C.orbitStabilizer_proj hz]
    exact ⟨g, hd, rfl⟩
  · rintro ⟨⟨z, hz, rfl⟩, hg⟩
    rw [mem_ofPred_eq, C.orbitStabilizer_proj hz] at hg
    obtain ⟨g', hg', he⟩ := hg
    obtain rfl := (H).subtype_injective he
    exact ⟨z, ⟨hz, hg'⟩, rfl⟩

/-- The subgroup, viewed inside the original circle, is generically constant. -/
theorem isOpen_dense_orbitStabilizer_branch (D : Submodule ℂ E) :
    IsOpen {q : C.branch D | orbitStabilizer q.val =
      (linearFixingSubgroup C.ρ D).map (H).subtype} ∧
    Dense {q : C.branch D | orbitStabilizer q.val =
      (linearFixingSubgroup C.ρ D).map (H).subtype} := by
  let := C.finite
  exact isOpen_dense_orbitStabilizer_eq_linearFixingSubgroup C.ρ C.isOpen_U C.continuousOn_proj
    C.isOpenMap_proj (fun _ ↦ C.orbitStabilizer_proj) D

/-- Coincident branch images in two charts have the same generic subgroup
of the original circle, hence the same order. -/
theorem branch_stabilizer_eq_of_eq {x' : L} (C' : hw.CircleQuotientChart u hgen t x')
    {D D' : Submodule ℂ E} (he : C.branch D = C'.branch D') :
    (linearFixingSubgroup C.ρ D).map (H).subtype =
      (linearFixingSubgroup C'.ρ D').map (stabilizer Circle x'.val).subtype := by
  obtain ⟨ho, hd⟩ := C.isOpen_dense_orbitStabilizer_branch D
  have hd' := (C'.isOpen_dense_orbitStabilizer_branch D').2
  rw [← he] at hd'
  exact eq_of_isOpen_dense_orbitStabilizer ⟨_, C.center_mem_branch D⟩ ho hd hd'

/-- Reflecting hyperplanes have genuine branching, with order calculated in
the original circle action at generic points of the branch. -/
theorem exists_branch_order (D : Submodule ℂ E)
    (hD : letI := C.finite
      D ∈ (ContRepresentation.toRepresentation ℂ H E C.ρ).reflectingHyperplanes) :
    ∃ r : ℕ, r = Nat.card (linearFixingSubgroup C.ρ D) ∧ 1 < r ∧
      1 - 1 / (r : ℚ) ∈ Ioo 0 1 ∧ ∃ W : Set (C.branch D), IsOpen W ∧ Dense W ∧
        ∀ q ∈ W, Nat.card (orbitStabilizer q.val) = r := by
  let := C.finite
  obtain ⟨ho, hd⟩ := C.isOpen_dense_orbitStabilizer_branch D
  refine ⟨_, rfl, one_lt_card_linearFixingSubgroup C.ρ D hD,
    linearFixingSubgroup_coeff_mem_Ioo C.ρ D hD, _, ho, hd, ?_⟩
  intro q hq
  rw [mem_ofPred.mp hq, Subgroup.card_map_of_injective (H).subtype_injective]

end CircleQuotientChart

/-- The free orbits form an open dense subset of the entire reduction at any
regular value of an effective holomorphic Hamiltonian circle action. -/
theorem isOpen_dense_free_circleReduction [T2Space X] [PreconnectedSpace X]
    [FaithfulSMul Circle X]
    (hh : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω fun y : X ↦ g • y)
    (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) u t) :
    IsOpen {q : Q | orbitStabilizer q = ⊥} ∧ Dense {q : Q | orbitStabilizer q = ⊥} := by
  constructor
  · apply isOpen_iff_forall_mem_open.mpr
    intro q hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨C⟩ := hw.nonempty_circleQuotientChart u hgen hh t hreg a
    let := C.finite
    have ho := isOpen_image_inter_orbitStabilizer_le C.ρ C.isOpenMap_proj
      (fun _ ↦ C.orbitStabilizer_proj) ⊥
    simp only [C.image_proj, le_bot_iff] at ho
    exact ⟨_, inter_subset_right, ho, C.mem_V, hq⟩
  · intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨C⟩ := hw.nonempty_circleQuotientChart u hgen hh t hreg a
    let := C.finite
    apply image_subset_closure_free_orbits C.ρ C.isOpen_U C.continuousOn_proj
      (fun _ ↦ C.orbitStabilizer_proj) C.injective
    rw [C.image_proj]
    exact C.mem_V

end LeanGeometry.Kahler.IsPositiveForm
