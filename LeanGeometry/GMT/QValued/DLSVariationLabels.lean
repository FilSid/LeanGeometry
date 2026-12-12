module

public import LeanGeometry.GMT.QValued.DLSApproxDiffChainRule
import LeanGeometry.GMT.QValued.DLSApproxDiffEnergy
import LeanGeometry.GMT.QValued.DLSDecomposition
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Compactness.Lindelof

/-! # Measurable sheet differentials on Lipschitz pieces -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

/-- Choose any nearest point to a fixed center. At a point where that
center singles out a value, all occurrences of the value have one common
derivative. The nearest-point rule itself need not be measurable. -/
private theorem nearest_derivative [NeZero Q] (g : Source m → Sym (Source n) Q)
    (z : Source n) : ∃ G : Source m → Source n,
      ∀ x b M, HasQFDerivAt g b M x → ∀ i,
        (∀ j, b i = b j ∨ dist z (b i) < dist z (b j)) →
        HasFDerivAt G (M i) x := by
  choose k hk using fun y => Finite.exists_min (fun i => dist z (sheets (g y) i))
  let G (y : Source m) := sheets (g y) (k y)
  refine ⟨G,?_⟩
  intro x b M h i hi
  obtain ⟨hc,u,hu,he,hd⟩ := hasQFDerivAt_iff_selection.mp h
  subst b
  have H (y : Source m) : ∃ j, G y = u y j ∧ dist z (u y j) ≤ dist z (u y i) := by
    obtain ⟨σ,hσ⟩ := enumeration_perm
      ((congrArg Subtype.val (hu y)).trans (ofFn_sheets _).symm)
    change sheets (g y) ∘ ⇑σ = u y at hσ
    obtain ⟨j,hj⟩ := σ.surjective (k y)
    refine ⟨j,?_,?_⟩
    · exact (congrArg (sheets (g y)) hj).symm.trans (congrFun hσ j)
    rw [← hσ,Function.comp_apply,Function.comp_apply,hj]
    exact hk y _
  have hG : G x = u x i := by
    obtain ⟨j,hj,hj'⟩ := H x
    exact hj.trans ((hi j).resolve_right (not_lt.mpr hj')).symm
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have step (j : Fin Q) : ∀ᶠ y in 𝓝 x, dist z (u y j) ≤ dist z (u y i) →
      ‖u y j - G x - M i (y - x)‖ ≤ ε * ‖y-x‖ := by
    rcases hi j with hij|hij
    · filter_upwards [(hd j).isLittleO.bound hε] with y hy _
      rw [hG,hij,hc i j hij]
      exact hy
    have he : ∀ᶠ y in 𝓝 x, dist z (u y i) < dist z (u y j) :=
      (continuousAt_const.dist (hd i).continuousAt).eventually_lt
        (continuousAt_const.dist (hd j).continuousAt) hij
    exact he.mono fun _ hh hh' => (not_lt.mpr hh' hh).elim
  filter_upwards [eventually_all.mpr step] with y hy
  obtain ⟨j,hj,hj'⟩ := H y
  rw [hj]
  exact hy j hj'

private theorem center_cover (b : Fin Q → Source n) (i : Fin Q) :
    ∃ k, ∀ j, b i = b j ∨ dist (denseSeq (Source n) k) (b i) <
      dist (denseSeq (Source n) k) (b j) := by
  let U (j : Fin Q) := {z | b i = b j ∨ dist z (b i) < dist z (b j)}
  have ho (j : Fin Q) : IsOpen (U j) := by
    by_cases h : b i = b j
    · simp [U,h]
    simp only [U,h,false_or]
    exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  obtain ⟨k,hk⟩ := (denseRange_denseSeq _).exists_mem_open (isOpen_iInter_of_finite ho)
    ⟨b i,mem_iInter.mpr fun j => or_iff_not_imp_left.mpr fun h =>
      (dist_self _).trans_lt (dist_pos.mpr h)⟩
  exact ⟨k,mem_iInter.mp hk⟩

/-- On the coincidence set of a Sobolev map and a global Lipschitz map,
a measurable choice of values determines a measurable differential. -/
private theorem measurable_on_piece [NeZero Q] (hf : MemMetricSobolev Ω 2 f)
    (ha : ∀ i, Measurable (fun x => a x i))
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x)
    {K : ℝ≥0} (hg : LipschitzWith K g) (i : Fin Q) :
    AEMeasurable (fun x => L x i) ((μΩ).restrict {x | f x = g x}) := by
  let : MeasurableSpace (Sym (Source n) Q) := borel _
  let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let Z := denseSeq (Source n)
  let U (k : ℕ) := {x | ∀ j, a x i = a x j ∨ dist (Z k) (a x i) < dist (Z k) (a x j)}
  have hU : (⋃ k, U k) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (center_cover (a x) i)
  have hmeas (k : ℕ) : MeasurableSet (U k) := by
    change MeasurableSet {x | ∀ j, _}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (ha i) (ha j)).union
        (measurableSet_lt (measurable_const.dist (ha i)) (measurable_const.dist (ha j)))
  have hm : NullMeasurableSet {x | f x = g x} μΩ :=
    nullMeasurableSet_eq_fun hf.2.1 hg.continuous.measurable.aemeasurable
  obtain ⟨S,hS,hs,he⟩ := hm.exists_measurable_subset_ae_eq
  rw [← Measure.restrict_congr_set he,← Measure.restrict_univ (μ := (μΩ).restrict S),← hU]
  apply AEMeasurable.iUnion
  intro k
  obtain ⟨G,hG⟩ := nearest_derivative g (Z k)
  apply (measurable_fderiv ℝ G).aemeasurable.congr
  have H : ∀ᵐ x ∂(μΩ).restrict S, x ∈ U k → fderiv ℝ G x = L x i := by
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hd,
      ae_restrict_of_ae (ae_restrict_mem Ω.isOpen.measurableSet),
      ae_restrict_of_ae (ae_restrict_of_ae (dls_ae_density_one hs)),
      ae_restrict_of_ae (ae_restrict_of_ae
        (ae_hasQFDerivAt_of_lipschitzOnWith Ω.isOpen hg.lipschitzOnWith))]
      with x hx hdx hxΩ hdens hdx' hxU
    obtain ⟨b,M,hb⟩ := hdx' hxΩ
    have hf' : HasApproxQFDerivAt f b M x := ⟨S,hdens hx,g,fun _ hy => hS hy,hb⟩
    obtain ⟨σ,hσ,hσ'⟩ := hdx.unique hf'
    rw [← hσ',Function.comp_apply]
    apply (hG x b M hb (σ i) ?_).fderiv
    intro j
    obtain ⟨l,rfl⟩ := σ.surjective j
    simpa only [← hσ,Function.comp_apply] using hxU l
  exact (ae_restrict_iff' (hmeas k)).mpr H

/-- Approximate sheet values determine the measurability of their
differentials, including in the presence of multiple points. -/
theorem dls_aemeasurable_sheet_deriv (hf : MemMetricSobolev Ω 2 f)
    (ha : ∀ i, Measurable (fun x => a x i))
    (hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (a x) (L x) x) (i : Fin Q) :
    AEMeasurable (fun x => L x i) μΩ := by
  let : NeZero Q := ⟨(lt_of_le_of_lt (Nat.zero_le _) i.isLt).ne'⟩
  cases m with
  | zero =>
    have h : (fun x => L x i) = fun _ => L 0 i :=
      funext fun x => congrArg (fun y => L y i) (Subsingleton.elim x 0)
    rw [h]
    exact aemeasurable_const
  | succ k =>
    choose r hr hs using fun y : Ω => Metric.isOpen_iff.mp Ω.isOpen y.1 y.2
    let U (y : Ω) := ball y.1 (r y)
    obtain ⟨I,hI,hsub⟩ := (HereditarilyLindelofSpace.isLindelof
      (Ω : Set (Source (k+1)))).elim_countable_subcover U (fun _ => isOpen_ball)
        (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
    refine AEMeasurable.mono_measure ?_ (Measure.restrict_mono hsub le_rfl)
    rw [biUnion_eq_iUnion]
    let : Countable I := hI.to_subtype
    apply AEMeasurable.iUnion
    rintro ⟨y,hy⟩
    let O : Opens (Source (k+1)) := ⟨U y,isOpen_ball⟩
    have hf' : MemMetricSobolev O 2 f := hf.mono (hs y)
    have hd' : ∀ᵐ x ∂volume.restrict (O : Set (Source (k+1))),
        HasApproxQFDerivAt f (a x) (L x) x :=
      ae_restrict_of_ae_restrict_of_subset (hs y) hd
    obtain ⟨g,K,hg,he⟩ := dls_lipschitz_coincidences isBounded_ball
      (IsDLSLipschitzDomain.ball y.1 (r y)) (NeZero.pos Q) hf'
    have he' : (⋃ j, {x | f x = g j x}) =ᵐ[volume.restrict (O : Set (Source (k+1)))] univ := by
      filter_upwards [he] with x hx
      exact propext ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr hx⟩
    have hh := AEMeasurable.iUnion (s := fun j => {x | f x = g j x})
      (fun j => measurable_on_piece hf' ha hd' (hg j) i)
    rw [Measure.restrict_congr_set he',Measure.restrict_univ] at hh
    exact hh

/-- A Borel representative of the pointwise sheet values and an a.e.
measurable simultaneous representative of their approximate derivatives. -/
theorem dls_measurable_derivative_labels (hf : MemMetricSobolev Ω 2 f) :
    ∃ (b : Source m → Fin Q → Source n) (M : Source m → Fin Q → Source m →L[ℝ] Source n),
      (∀ i, Measurable (fun x => b x i)) ∧
      (∀ i, AEMeasurable (fun x => M x i) μΩ) ∧
      ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (b x) (M x) x := by
  let : MeasurableSpace (Sym (Source n) Q) := borel _
  let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
  obtain ⟨u,hu,he⟩ := ae_measurable_selection hf.2.1
  let b (x : Source m) (i : Fin Q) := u i x
  have hh : ∀ᵐ x ∂μΩ, ∃ M, HasApproxQFDerivAt f (b x) M x := by
    filter_upwards [dls_corollary_2_7_open hf,he] with x hx he'
    obtain ⟨c,N,S,hS,g,hg,hd⟩ := hx
    obtain ⟨σ,hσ⟩ := enumeration_perm
      (he'.trans (congrArg Subtype.val ((hg hS.2.1).trans hd.1)))
    change c ∘ ⇑σ = b x at hσ
    obtain ⟨hc,w,hw,hw',hd'⟩ := hasQFDerivAt_iff_selection.mp hd
    refine ⟨N ∘ σ,S,hS,g,hg,hasQFDerivAt_iff_selection.mpr ?_⟩
    rw [← hσ]
    refine ⟨fun i j hij => hc (σ i) (σ j) hij,fun y => w y ∘ σ,?_,congrArg (· ∘ σ) hw',fun i => hd' _⟩
    intro y
    exact (Subtype.ext (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm (w y)))).trans (hw y)
  choose! M hM using fun (x : Source m) (hx : ∃ M, HasApproxQFDerivAt f (b x) M x) => hx
  have hd : ∀ᵐ x ∂μΩ, HasApproxQFDerivAt f (b x) (M x) x := hh.mono hM
  exact ⟨b,M,hu,dls_aemeasurable_sheet_deriv hf hu hd,hd⟩

end LeanGeometry.QValued
