module

public import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
public import LeanGeometry.GMT.QValued.DLSApproxDiffSpeed
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-! # Sheetwise energy and intrinsic energy, DLS Proposition 2.17

Localize to balls, transfer strong sheet derivatives by full-density
coincidences, and use the metric speed formula. There is no boundary
regularity assumption on the open domain.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {p : ℝ≥0∞}
  {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {b c : Fin m → Source m → ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- Transfer a property of strong derivatives valid a.e. on each
Lipschitz coincidence set to approximate derivatives on the domain. -/
theorem MemMetricSobolev.ae_of_differentiable_coincidences
    (hf : MemMetricSobolev Ω p f)
    {P : Source m → (Fin Q → Source n) → (Fin Q → Source m →L[ℝ] Source n) → Prop}
    (h : ∀ (g : Source m → Sym (Source n) Q) (K : ℝ≥0), LipschitzWith K g →
      ∀ᵐ x ∂μΩ, f x = g x → ∀ a L, HasQFDerivAt g a L x → P x a L) :
    ∀ᵐ x ∂μΩ, ∃ a L, HasApproxQFDerivAt f a L x ∧ P x a L := by
  let : MeasurableSpace (Sym (Source n) Q) := borel _
  let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  apply hf.ae_of_lipschitz_coincidences
  intro u K hu
  have hd : ∀ᵐ x ∂volume, x ∈ Ω → ∃ a L, HasQFDerivAt u a L x := by
    by_cases hQ : Q = 0
    · subst Q
      refine Eventually.of_forall fun x _ => ⟨sheets (u x),fun _ => 0,
        hasQFDerivAt_iff_selection.mpr ⟨fun _ _ _ => rfl,fun y => sheets (u y),
          fun y => Subtype.ext (ofFn_sheets _),rfl,fun i => Fin.elim0 i⟩⟩
    let : NeZero Q := ⟨hQ⟩
    exact ae_hasQFDerivAt_of_lipschitzOnWith Ω.isOpen hu.lipschitzOnWith
  have hm : NullMeasurableSet {x | f x = u x} μΩ :=
    nullMeasurableSet_eq_fun hf.2.1 hu.continuous.measurable.aemeasurable
  obtain ⟨U,hU,hs,he⟩ := hm.exists_measurable_subset_ae_eq
  filter_upwards [he,ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (dls_ae_density_one (hs.inter Ω.isOpen.measurableSet)),
    ae_restrict_of_ae hd,h u K hu] with x hx hxΩ ht hd' hp heq
  obtain ⟨a,L,H⟩ := hd' hxΩ
  exact ⟨a,L,⟨_,ht ⟨(iff_of_eq hx).mpr heq,hxΩ⟩,u,fun _ hy => hU hy.1,H⟩,hp heq a L H⟩

/-- Corollary 2.7 holds on every open set, bounded or unbounded. -/
theorem dls_corollary_2_7_open (hf : MemMetricSobolev Ω p f) :
    ∀ᵐ x ∂μΩ, ∃ a L, HasApproxQFDerivAt f a L x := by
  simpa using hf.ae_of_differentiable_coincidences (Ω := Ω) (P := fun _ _ _ => True)
    (fun _ _ _ => Eventually.of_forall fun _ _ _ _ _ => trivial)

/-- Pointwise identity (2.17) for every exponent, all coordinate directions
and every labeling of the approximate derivative simultaneously. -/
theorem dls_partial_sq_eq_sheet_sum (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω p f) (hc : IsLeastSobolevBound Ω p f b) :
    ∀ᵐ x ∂μΩ, ∀ a L, HasApproxQFDerivAt f a L x → ∀ j, b j x ^ 2 =
      ∑ i, ‖L i (EuclideanSpace.single j 1)‖ ^ 2 := by
  have h : ∀ᵐ x ∂μΩ, ∃ a L, HasApproxQFDerivAt f a L x ∧
      ∀ j, b j x ^ 2 = ∑ i, ‖L i (EuclideanSpace.single j 1)‖ ^ 2 := by
    apply hf.ae_of_differentiable_coincidences
    intro g K hg
    have hg' := (memMetricSobolev_of_lipschitz Ω Ω.isOpen hb hg.dist_le_mul p hf.1).1
    obtain ⟨c,hc'⟩ := hg'.exists_least_bound Ω.isOpen hb
    filter_upwards [ae_all_iff.mpr (hc.ae_eq_on_eq hb hf hg' hc'),
      dls_lipschitz_sheet_energy hb hf.1 hg hc'] with x hx hx' hfg a L hd j
    exact (congrArg (· ^ 2) (hx j hfg)).trans (hx' a L hd j)
  filter_upwards [h] with x hx a L hd j
  obtain ⟨a',L',hd',he⟩ := hx
  obtain ⟨σ,_,hσ⟩ := hd'.unique hd
  rw [he j,← hσ]
  exact Equiv.sum_comp σ (fun i => ‖L i (EuclideanSpace.single j 1)‖ ^ 2)

/-- Formula (2.16) for an arbitrary choice of the approximate derivatives
on a full-measure set. The sheet sum is integrable without requiring
measurability of a particular labeling. -/
theorem dls_dirichlet_of_approx (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f)
    {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x) :
    IntegrableOn (fun x => ∑ j, ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2)
      (Ω : Set (Source m)) ∧
    HasDirichletEnergy Ω f (∫ x in (Ω : Set (Source m)),
      ∑ j, ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2) := by
  obtain ⟨c,hc⟩ := hf.exists_least_bound Ω.isOpen hb
  have he : (fun x => ∑ j, (c j x)^2) =ᵐ[μΩ]
      (fun x => ∑ j, ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2) := by
    filter_upwards [hd,dls_partial_sq_eq_sheet_sum hb hf hc] with x hx he
    exact Finset.sum_congr rfl fun j _ => he _ _ hx j
  have hi : Integrable (fun x => ∑ j, (c j x)^2) μΩ :=
    integrable_finsetSum Finset.univ fun j _ => (hc.1.1 j).1.integrable_sq
  exact ⟨hi.congr he,hf,c,hc,(integral_congr_ae he).symm⟩

/-- **DLS Proposition 2.17**. Construct both descriptions of the gradient,
prove (2.17) simultaneously for every coordinate, and identify the energy
of Definition 0.6 with the integral (2.16). -/
theorem dls_proposition_2_17 (hb : Bornology.IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) :
    ∃ (c : Fin m → Source m → ℝ) (a : Source m → Fin Q → Source n)
        (L : Source m → Fin Q → Source m →L[ℝ] Source n),
      IsLeastSobolevBound Ω 2 f c ∧
      (∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x ∧
        ∀ j, c j x ^ 2 = ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2) ∧
      IntegrableOn (fun x => ∑ j, ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2)
        (Ω : Set (Source m)) ∧
      HasDirichletEnergy Ω f (∫ x in (Ω : Set (Source m)),
        ∑ j, ∑ i, ‖L x i (EuclideanSpace.single j 1)‖ ^ 2) := by
  obtain ⟨c,hc⟩ := hf.exists_least_bound Ω.isOpen hb
  choose! a L hd using fun (x : Source m) (hx : ∃ a L, HasApproxQFDerivAt f a L x) => hx
  have hd' : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x :=
    (dls_corollary_2_7_open hf).mono hd
  refine ⟨c,a,L,hc,?_,dls_dirichlet_of_approx hb hf hd'⟩
  filter_upwards [hd',dls_partial_sq_eq_sheet_sum hb hf hc] with x hx he
  exact ⟨hx,he _ _ hx⟩

end LeanGeometry.QValued
