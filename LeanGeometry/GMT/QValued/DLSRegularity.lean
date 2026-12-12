module

public import LeanGeometry.GMT.QValued.Matching
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Analytic sheets and the singular set

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definition 0.10 and the relative-closedness assertion of Theorem 0.11, p. 4.
The definition is insensitive to changing the map on a null set. The
topological assertion requires neither minimality nor a dimension bound.
-/

public section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : ℕ}

/-- DLS Definition 0.10. On one open neighborhood the sheets are analytic,
reconstruct the unordered map almost everywhere, and each pair is either
identical throughout the neighborhood or distinct at every point. -/
@[expose] def IsDLSRegularAt (Ω : Set X) (f : X → Sym E Q) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ∃ u : Fin Q → X → E,
    (∀ i, AnalyticOnNhd ℝ (u i) U) ∧
    (∀ᵐ y ∂volume.restrict U, (List.ofFn (fun i => u i y) : Multiset E) = (f y).val) ∧
    ∀ i j, EqOn (u i) (u j) U ∨ ∀ y ∈ U, u i y ≠ u j y

/-- Singular points in the domain, excluding the exterior and the boundary
when Ω is open. -/
@[expose] def dlsSingularSet (Ω : Set X) (f : X → Sym E Q) : Set X :=
  {x | x ∈ Ω ∧ ¬ IsDLSRegularAt Ω f x}

variable {Ω : Set X} {f g : X → Sym E Q}

theorem IsDLSRegularAt.congr {x : X} (hf : IsDLSRegularAt Ω f x)
    (he : f =ᵐ[volume.restrict Ω] g) : IsDLSRegularAt Ω g x := by
  obtain ⟨U,hU,hx,hsub,u,hu,hrep,hdis⟩ := hf
  refine ⟨U,hU,hx,hsub,u,hu,?_,hdis⟩
  filter_upwards [hrep,ae_restrict_of_ae_restrict_of_subset hsub he] with y hy heq
  exact hy.trans (congrArg Subtype.val heq)

theorem dlsSingularSet_congr (he : f =ᵐ[volume.restrict Ω] g) :
    dlsSingularSet Ω f = dlsSingularSet Ω g := by
  ext x
  exact and_congr_right fun _ =>
    not_congr ⟨fun h => IsDLSRegularAt.congr h he, fun h => IsDLSRegularAt.congr h he.symm⟩

theorem isOpen_dls_regular (Ω : Set X) (f : X → Sym E Q) :
    IsOpen {x | IsDLSRegularAt Ω f x} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨U,hU,hx,hsub,u,hu,hrep,hdis⟩
  exact ⟨U,fun y hy => ⟨U,hU,hy,hsub,u,hu,hrep,hdis⟩,hU,hx⟩

/-- Relative closedness in Theorem 0.11. This conclusion alone gives no
estimate on Hausdorff dimension or cardinality. -/
theorem dls_singularSet_relatively_closed (Ω : Set X) (f : X → Sym E Q) :
    IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsSingularSet Ω f) := by
  have he : (Subtype.val : Ω → X) ⁻¹' dlsSingularSet Ω f =
      ((Subtype.val : Ω → X) ⁻¹' {x | IsDLSRegularAt Ω f x})ᶜ := by
    ext x
    exact and_iff_right x.property
  rw [he]
  exact ((isOpen_dls_regular Ω f).preimage continuous_subtype_val).isClosed_compl

end LeanGeometry.QValued
