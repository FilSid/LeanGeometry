module

public import LeanGeometry.Ilmanen1995.MaterialBoundaryOpenEdgeCatalog
import all LeanGeometry.Ilmanen1995.MaterialCutOpenTopology

/-! # Open-edge lifts indexed by the admissible material shores -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology

local notation "I°" => Ioo (0 : ℝ) 1

/-- Every open-parameter fiber has exactly the listed shores. Each shore
is continuous and projects to the given normalized material path. -/
public structure MaterialOpenEdgeLiftCatalog {M : Type*} [TopologicalSpace M]
    (A : Set M) (path : I° → M) (L : Type*) where
  lift : L → I° → MaterialCutOpen A
  continuous_lift : ∀ l, Continuous (lift l)
  project_lift : ∀ l t, (lift l t).project.val = path t
  boundary_lift : ∀ l t, lift l t ∈ MaterialCutOpen.boundary A
  existsUnique_lift : ∀ t z, z.project.val = path t → ∃! l, lift l t = z

namespace MaterialOpenEdgeLiftCatalog

variable {M : Type*} [TopologicalSpace M] {A : Set M} {path : I° → M}

/-- Transport a lift catalogue along an exact equivalence of labels. -/
@[expose] public def reindex {L J : Type*} (B : MaterialOpenEdgeLiftCatalog A path J) (E : L ≃ J) :
    MaterialOpenEdgeLiftCatalog A path L where
  lift := B.lift ∘ E
  continuous_lift := fun l ↦ B.continuous_lift (E l)
  project_lift := fun l ↦ B.project_lift (E l)
  boundary_lift := fun l ↦ B.boundary_lift (E l)
  existsUnique_lift := by
    intro t z hz
    obtain ⟨j,hj,hj'⟩ := B.existsUnique_lift t z hz
    refine ⟨E.symm j,?_,fun l hl ↦ E.injective ((hj' (E l) hl).trans (E.apply_symm_apply j).symm)⟩
    change B.lift (E (E.symm j)) t = z
    simpa only [E.apply_symm_apply] using hj

/-- A material path missing the physical closure has an empty fibre at
every parameter. -/
@[expose] public def ofEmpty {L : Type*} [IsEmpty L]
    (h : ∀ t, path t ∉ closure A) : MaterialOpenEdgeLiftCatalog A path L where
  lift l := isEmptyElim l
  continuous_lift l := isEmptyElim l
  project_lift l := isEmptyElim l
  boundary_lift l := isEmptyElim l
  existsUnique_lift t z hz := (h t (hz ▸ z.project.property)).elim

/-- A continuous original edge shore that exhausts each fibre gives
the exact single-label catalogue. -/
@[expose] public def ofUnique {L : Type*} [Subsingleton L] (l₀ : L)
    (g : I° → MaterialCutOpen A) (hg : Continuous g)
    (hP : ∀ t, (g t).project.val = path t)
    (hB : ∀ t, g t ∈ MaterialCutOpen.boundary A)
    (hU : ∀ t z, z.project.val = path t → z = g t) :
    MaterialOpenEdgeLiftCatalog A path L where
  lift _ := g
  continuous_lift _ := hg
  project_lift _ := hP
  boundary_lift _ := hB
  existsUnique_lift t z hz := ⟨l₀,(hU t z hz).symm,fun l _ ↦ Subsingleton.elim l l₀⟩

/-- At an individual open parameter the catalogue is an equivalence
with the full fibre of the physical projection. -/
public noncomputable def fiberEquiv {L : Type*} (B : MaterialOpenEdgeLiftCatalog A path L)
    (t : I°) : L ≃ {z : MaterialCutOpen A // z.project.val = path t} :=
  Equiv.ofBijective (fun l ↦ ⟨B.lift l t,B.project_lift l t⟩) <| by
    constructor
    · intro l l' h
      have hval := congrArg Subtype.val h
      obtain ⟨j,_,hJ⟩ := B.existsUnique_lift t (B.lift l' t) (B.project_lift l' t)
      exact (hJ l hval).trans (hJ l' rfl).symm
    · rintro ⟨z,hz⟩
      obtain ⟨l,hl,_⟩ := B.existsUnique_lift t z hz
      exact ⟨l,Subtype.ext hl⟩

end MaterialOpenEdgeLiftCatalog

namespace MaterialFaceSlitFamily

variable {M ι : Type*} [TopologicalSpace M] {U V : Set M}
  [Finite ι] [Finite (ConnectedComponents ↥U)] (F : MaterialFaceSlitFamily U)
  (α : ι → ℝ → M) {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p) (hU : IsOpen U)
  (hOutside : ∀ i, Disjoint (α i '' Icc (0 : ℝ) 1) U)
  (f : ConnectedComponents ↥U) (d : F.RefinedSlitIndex (n := n) f)

local notation "E" => Σ i, Fin (n i)
local notation "edge" => (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "Γ" => Sum.elim α F.path
local notation "A" => MaterialFaceSlitFamily.finalFace F f
local notation "path" => periodicGraphEdgePath Γ p edge

include data in
/-- Restrict the normalized parameter from the same mixed subdivision
to the actual open refined slit. -/
@[expose] public noncomputable def refinedSlitParameter (t : I°) :
    ↥(F.refinedSlitOpenEdge α p f d) :=
  ⟨path t.val, by
    change path t.val ∈ periodicGraphOpenEdge Γ p edge
    rw [← data.interior edge]
    exact mem_image_of_mem _ t.property⟩

include data in
omit [Finite ι] [Finite (ConnectedComponents ↥U)] in
public theorem continuous_refinedSlitParameter :
    Continuous (F.refinedSlitParameter α data f d) := by
  let u (t : I°) : unitInterval := ⟨t.val,Ioo_subset_Icc_self t.property⟩
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  exact ((data.embed edge).continuous.comp hu).subtype_mk _

/-- The two actual signed R34 lifts are an exhaustive catalogue on the
normalized parameter of the selected slit. -/
@[expose] public noncomputable def refinedSlitOpenEdgeCatalog :
    MaterialOpenEdgeLiftCatalog A (fun t ↦ path t.val) Bool where
  lift b t := F.refinedSlitOpenEdgeLift α data hU hOutside f d b (F.refinedSlitParameter α data f d t)
  continuous_lift b :=
    (F.continuous_refinedSlitOpenEdgeLift α data hU hOutside f d b).comp
      (F.continuous_refinedSlitParameter α data f d)
  project_lift _ _ := rfl
  boundary_lift _ t :=
    F.refinedSlitOpenEdge_subset_frontier α data hU hOutside f d
      (F.refinedSlitParameter α data f d t).property
  existsUnique_lift := by
    intro t z hz
    let x := F.refinedSlitParameter α data f d t
    let lift b := F.refinedSlitOpenEdgeLift α data hU hOutside f d b x
    let q := (lift false).project
    have hzQ : z.project = q := Subtype.ext hz
    let toGerm := MaterialCutOpen.projectFiberEquiv q
    let s := toGerm ⟨z,hzQ⟩
    let e := F.refinedSlitGermEquiv α data hU hOutside f d x
    obtain ⟨b,hb⟩ := e.surjective s
    have hLift (l : Bool) : (lift l).project = q := rfl
    have hRead (l : Bool) : toGerm ⟨lift l,hLift l⟩ = e l := by rfl
    refine ⟨b,congrArg Subtype.val (toGerm.injective ((hRead b).trans hb)),?_⟩
    intro l hl
    apply e.injective
    have hEq : (⟨lift l,hLift l⟩ : {z : MaterialCutOpen A // z.project = q}) = ⟨z,hzQ⟩ :=
      Subtype.ext hl
    exact (hRead l).symm.trans ((congrArg toGerm hEq).trans hb.symm)

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
