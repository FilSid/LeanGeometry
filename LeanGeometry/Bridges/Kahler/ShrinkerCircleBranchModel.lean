module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
public import LeanGeometry.Geometry.Complex.ReflectionCoordinates
import TauCeti.Topology.Algebra.ProperAction.Slice
import TauCeti.Topology.Algebra.ProperAction.Basic

/-! # Local power charts on the reduced space

At a generic point of a branch, shrink the transverse slice to remove identifications
by elements outside the pointwise stabilizer. In the resulting chart on the actual
orbit space the reduction projection is the power map in one normal coordinate.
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

namespace CircleQuotientChart

variable {hw u hgen t x} (C : hw.CircleQuotientChart u hgen t x)

variable (D : Submodule ℂ (Fin (n - 1) → ℂ))
local notation "K" => (linearFixingSubgroup C.ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E C.ρ)

/-- A neighborhood in the reduction on which the quotient map has a power model.
The smaller transverse domain is invariant under the pointwise stabilizer. -/
structure BranchPowerChart where
  B : ReflectionCoordinates C.ρ D
  U : Set E
  isOpen_U : IsOpen U
  subset : U ⊆ (C.U : Set E)
  invariant : ∀ (g : K) (z : E), z ∈ U → C.ρ g.val z ∈ U
  isolated : ∀ (g : H) (z : E), z ∈ U → C.ρ g z ∈ U → g ∈ K
  isOpen_image : IsOpen (C.proj '' U)
  isOpen_target : IsOpen (B.powerMap '' U)
  e : C.proj '' U ≃ₜ B.powerMap '' U
  e_proj : ∀ z : U, (e ⟨C.proj z.val, mem_image_of_mem _ z.property⟩ : ℂ × D) = B.powerMap z.val

private theorem exists_homeomorph_image {A Y Z : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] [TopologicalSpace Z] {U : Set A} (f : A → Y) (g : A → Z)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hof : IsOpenMap (U.domRestrict f)) (hog : IsOpenMap (U.domRestrict g))
    (he : ∀ x ∈ U, ∀ y ∈ U, f x = f y ↔ g x = g y) :
    ∃ e : f '' U ≃ₜ g '' U, ∀ x : U, (e ⟨f x.val, mem_image_of_mem _ x.property⟩ : Z) = g x.val := by
  let F : C(U, f '' U) := ⟨imageFactorization f U, hf.domRestrict.subtype_mk _⟩
  let G : C(U, g '' U) := ⟨imageFactorization g U, hg.domRestrict.subtype_mk _⟩
  have hF : Topology.IsQuotientMap F :=
    (hof.codRestrict _).isQuotientMap F.continuous imageFactorization_surjective
  have hG : Topology.IsQuotientMap G :=
    (hog.codRestrict _).isQuotientMap G.continuous imageFactorization_surjective
  have h (x y : U) : Setoid.ker F x y ↔ Setoid.ker G x y := by
    rw [Setoid.ker_def, Setoid.ker_def, ← Subtype.coe_inj, ← Subtype.coe_inj (a := G x)]
    exact he x x.property y y.property
  refine ⟨hF.homeomorph.symm.trans ((Homeomorph.Quotient.congrRight h).trans hG.homeomorph), ?_⟩
  intro x
  change (((Homeomorph.Quotient.congrRight h).trans hG.homeomorph)
    (hF.homeomorph.symm (hF.homeomorph (Quotient.mk (Setoid.ker F) x))) : Z) = g x.val
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem proj_eq_iff {z w : E} (hz : z ∈ C.U) (hw' : w ∈ C.U) :
    C.proj z = C.proj w ↔ ∃ g : H, C.ρ g z = w := by
  constructor
  · intro he
    obtain ⟨a, ha⟩ := orbitRel_apply.mp (Quotient.exact he.symm)
    obtain ⟨g, -, hg⟩ := (C.smul_eq_iff z hz w hw' a).mp ha
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact (Quotient.sound (orbitRel_apply.mpr
      ⟨g.val, (C.smul_eq_iff z hz w hw' g.val).mpr ⟨g, rfl, hg⟩⟩)).symm

/-- Power charts exist over every point with the generic stabilizer of the branch.
The transverse neighborhood can be taken inside any prescribed neighborhood of the lift. -/
theorem exists_branchPowerChart (hD : Module.finrank ℂ (E ⧸ D) = 1)
    {z : E} (hz : z ∈ C.U)
    (hs : orbitStabilizer (C.proj z) = (K).map (H).subtype)
    {W : Set E} (hW : W ∈ 𝓝 z) :
    ∃ P : C.BranchPowerChart D, z ∈ P.U ∧ P.U ⊆ W := by
  let := C.finite
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  let hc : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction C.ρ
  let : ContinuousSMul H E := ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  let := TauCeti.properSMul_of_compactSpace H E
  obtain ⟨B⟩ := nonempty_reflectionCoordinates C.ρ D C.injective hD
  have hk : stabilizer H z = K := by
    rw [stabilizer_eq_of_linearSliceAction C.ρ (fun _ _ ↦ rfl)]
    exact Subgroup.map_injective (H).subtype_injective ((C.orbitStabilizer_proj hz).symm.trans hs)
  obtain ⟨S, ho, hm, hsub, hsep⟩ :=
    ProperSMul.exists_slice H z (inter_mem (C.isOpen_U.mem_nhds hz) hW)
  have hu : (S : Set E) ⊆ C.U := hsub.trans inter_subset_left
  have hp : IsOpenMap ((S : Set E).domRestrict C.proj) :=
    C.isOpenMap_proj.comp (ho.isOpenMap_inclusion hu)
  have hiso (g : H) (y : E) (hy : y ∈ S) (hgy : C.ρ g y ∈ S) : g ∈ K :=
    hk ▸ hsep g y hy hgy
  have he (y : E) (hy : y ∈ S) (w : E) (hw' : w ∈ S) :
      C.proj y = C.proj w ↔ B.powerMap y = B.powerMap w := by
    rw [C.proj_eq_iff (hu hy) (hu hw'), B.powerMap_eq_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, hiso g y hy (hg ▸ hw')⟩, hg⟩,
      fun ⟨g, hg⟩ ↦ ⟨g.val, hg⟩⟩
  obtain ⟨e, he'⟩ := exists_homeomorph_image C.proj B.powerMap (C.continuousOn_proj.mono hu)
    B.continuous_powerMap.continuousOn hp (B.isOpenMap_powerMap.domRestrict ho) he
  have hoi : IsOpen (C.proj '' (S : Set E)) := by rw [← range_domRestrict]; exact hp.isOpen_range
  refine ⟨⟨B, S, ho, hu, ?_, hiso, hoi, B.isOpenMap_powerMap _ ho, e, he'⟩, hm,
    hsub.trans inter_subset_right⟩
  intro g y hy
  let : SMul (stabilizer H z) E := (inferInstance : MulAction (stabilizer H z) E).toSMul
  exact S.smul_mem (⟨g.val, hk.symm ▸ g.property⟩ : stabilizer H z) hy

/-- On a relatively open dense set of the branch, the actual orbit projection
admits a power chart. -/
theorem exists_open_dense_branchPowerChart
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) :
    ∃ S : Set (C.branch D), IsOpen S ∧ Dense S ∧
      ∀ q ∈ S, ∃ P : C.BranchPowerChart D, q.val ∈ C.proj '' P.U := by
  let := C.finite
  obtain ⟨ho, hd⟩ := C.isOpen_dense_orbitStabilizer_branch D
  refine ⟨_, ho, hd, ?_⟩
  intro q hq
  obtain ⟨z, ⟨hz, _⟩, heq⟩ := q.property
  change orbitStabilizer q.val = (K).map (H).subtype at hq
  rw [← heq] at hq
  obtain ⟨P, hp, -⟩ := C.exists_branchPowerChart D
    ((σ).finrank_quotient_of_mem_reflectingHyperplanes hD) hz hq univ_mem
  exact ⟨P, z, hp, heq⟩

namespace BranchPowerChart

variable {C D} (P : C.BranchPowerChart D)

private theorem mem_iff_fst_eq_zero (z : E) :
    z ∈ D ↔ (P.B.e z).1 = 0 := by
  constructor
  · intro hz
    exact congrArg Prod.fst (P.B.map_subtype ⟨z, hz⟩)
  · intro hz
    have he : z = ((P.B.e z).2 : E) := by
      apply P.B.e.injective
      rw [P.B.map_subtype]
      exact Prod.ext hz rfl
    exact he.symm ▸ (P.B.e z).2.property

private theorem stabilizer_eq_of_mem {z : E} (hz : z ∈ P.U) (hd : z ∈ D) :
    (σ).stabilizer z = K := by
  apply le_antisymm
  · intro g hg
    have h : C.ρ g z = z := hg
    exact P.isolated g z hz (h.symm ▸ hz)
  · exact iInf_le _ (⟨z, hd⟩ : D)

private theorem stabilizer_eq_bot_of_notMem {z : E} (hz : z ∈ P.U) (hd : z ∉ D) :
    (σ).stabilizer z = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro g hg
  have h : C.ρ g z = z := hg
  let k : K := ⟨g, P.isolated g z hz (h.symm ▸ hz)⟩
  have hk : P.B.χ k • (P.B.e z).1 = (P.B.e z).1 :=
    (congrArg Prod.fst (P.B.map_action k z)).symm.trans
      (congrArg (fun w ↦ (P.B.e w).1) h)
  have hm : P.B.χ k ∈ stabilizer (rootsOfUnity (Nat.card K) ℂ) (P.B.e z).1 := hk
  rw [TauCeti.stabilizer_rootsOfUnity_of_ne_zero
    (mt (P.mem_iff_fst_eq_zero z).mpr hd), Subgroup.mem_bot] at hm
  exact congrArg Subtype.val (P.B.χ.injective (hm.trans P.B.χ.map_one.symm))

private theorem proj_mem_branch_iff
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes) {z : E} (hz : z ∈ P.U) :
    C.proj z ∈ C.branch D ↔ z ∈ D := by
  let := C.finite
  refine ⟨fun h ↦ ?_, fun hd ↦ ⟨_, ⟨P.subset hz, hd⟩, rfl⟩⟩
  obtain ⟨g, -, hg⟩ := (σ).mem_reflectingHyperplanes.mp hD
  have hg' : (C.ρ g).toLinearMap.fixedSubmodule = D := hg
  rw [← hg', C.branch_fixedSubmodule] at h
  have hs : g.val ∈ orbitStabilizer (C.proj z) := h.2
  rw [C.orbitStabilizer_proj (P.subset hz)] at hs
  obtain ⟨a, ha, heq⟩ := hs
  obtain rfl := (H).subtype_injective heq
  rw [← hg']
  exact ha

/-- In the power chart the branch itself is exactly the coordinate hyperplane. -/
theorem mem_branch_iff
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (q : ↥(C.proj '' P.U)) : q.val ∈ C.branch D ↔ (P.e q).val.1 = 0 := by
  let := C.finite
  obtain ⟨q, z, hz, rfl⟩ := q
  change C.proj z ∈ C.branch D ↔ (P.e ⟨_, z, hz, rfl⟩ : ℂ × D).1 = 0
  rw [P.proj_mem_branch_iff hD hz, P.e_proj ⟨z, hz⟩]
  exact (P.mem_iff_fst_eq_zero z).trans (pow_eq_zero_iff Nat.card_pos.ne').symm

/-- On the branch the full circle stabilizer is the pointwise stabilizer,
and every other point of this chart is free. -/
theorem orbitStabilizer_eq
    (hD : letI := C.finite
      D ∈ (σ).reflectingHyperplanes)
    (q : ↥(C.proj '' P.U)) :
    (q.val ∈ C.branch D → orbitStabilizer q.val = (K).map (H).subtype) ∧
    (q.val ∉ C.branch D → orbitStabilizer q.val = ⊥) := by
  obtain ⟨q, z, hz, rfl⟩ := q
  have hi := P.proj_mem_branch_iff hD hz
  change (C.proj z ∈ _ → orbitStabilizer (C.proj z) = _) ∧
    (C.proj z ∉ _ → orbitStabilizer (C.proj z) = _)
  rw [C.orbitStabilizer_proj (P.subset hz)]
  exact ⟨fun h ↦ congrArg (Subgroup.map (H).subtype)
      (P.stabilizer_eq_of_mem hz (hi.mp h)), fun h ↦ by
        rw [P.stabilizer_eq_bot_of_notMem hz (mt hi.mpr h), Subgroup.map_bot]⟩

end BranchPowerChart
end CircleQuotientChart
end LeanGeometry.Kahler.IsPositiveForm
