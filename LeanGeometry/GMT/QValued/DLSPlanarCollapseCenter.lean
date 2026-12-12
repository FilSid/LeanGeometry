module

public import LeanGeometry.GMT.QValued.DLSTwoRayInvariance
public import LeanGeometry.GMT.QValued.DLSIntervalRigidity
public import LeanGeometry.GMT.QValued.DLSSupport
import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
import LeanGeometry.GMT.QValued.DLSTraceBall
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-! # DLS Proposition 3.22. Centered maps on arbitrary open sets -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {x y : Source m} {r R α : ℝ}
local notation "X" => Source m
variable {K L : ℕ} {A B' : Sym (Source n) Q}
local notation "Y" => Source n
local notation "Z" => Sym Y Q
local notation "o" => Sym.replicate Q (0:Y)


/-- The set Σ_{Q,f} of full multiplicity points in the open domain. -/
@[expose] def dlsFullMultiplicity (Ω : Set X) (f : X → Z) : Set X :=
  {y | y ∈ Ω ∧ ∃ a, f y = Sym.replicate Q a}

theorem dls_mem_fullMultiplicity_iff {U : Set X} :
    x ∈ dlsFullMultiplicity U f ↔ x ∈ U ∧ dlsSupportCard (f x) ≤ 1 :=
  and_congr_right fun _ => (dlsSupportCard_le_one_iff _).symm

theorem dls_fullMultiplicity_closed (hc : ContinuousOn f Ω) :
    IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsFullMultiplicity Ω f) := by
  have he : (Subtype.val : Ω → X) ⁻¹' dlsFullMultiplicity Ω f =
      {y : Ω | ∃ a, f y = Sym.replicate Q a} := by
    ext y
    exact and_iff_right y.property
  rw [he]
  exact dls_full_multiplicity_isClosed hc

/-- Centered minimizers, localized to balls. The nonzero condition is
derived below from connectedness and the frequency theorem. -/
structure IsDLSCenteredMinimizer (Ω : Opens X) (f : X → Z) : Prop where
  continuousOn : ContinuousOn f Ω
  centered : ∀ y, sheetBarycenter (f y) = 0
  minimizing : ∀ {x : X} {r : ℝ}, ball x r ⊆ (Ω : Set X) →
    IsDirMinimizing ⟨ball x r,isOpen_ball⟩ f
  nonzero : ∀ {x : X} {r : ℝ}, 0 < r → ball x r ⊆ (Ω : Set X) →
    ∃ y ∈ ball x r, f y ≠ o

theorem sheetBarycenter_dilate (t : ℝ) (P : Z) :
    sheetBarycenter (dilate t P) = t • sheetBarycenter P := by
  have h : (List.ofFn (fun i => t • sheets P i) : Multiset Y) = (dilate t P).val := by
    change _ = Multiset.map (t • ·) P.val
    rw [← ofFn_sheets P,List.ofFn_comp',Multiset.map_coe]
  rw [sheetBarycenter_of_labels h,← Finset.smul_sum,smul_comm,sheetBarycenter]

variable [NeZero Q]

theorem sheetBarycenter_lipschitz : LipschitzWith 1 (sheetBarycenter : Z → Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro P T
  rw [NNReal.coe_one,one_mul]
  apply le_of_sq_le_sq _ dist_nonneg
  have h : (1:ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  refine (le_mul_of_one_le_left (sq_nonneg _) h).trans ?_
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (matchingDist_sq_centered_add P T).symm.le

theorem centeredSheets_lipschitz : LipschitzWith 1 (centeredSheets : Z → Z) :=
  (dls_short_factors (fun P T => (dls_center_distance (E:=Y) (Q:=Q) P T).le)).1

theorem centeredSheets_eq_zero_iff (P : Z) :
    centeredSheets P = o ↔ ∃ a, P = Sym.replicate Q a := by
  constructor
  · intro he
    refine ⟨sheetBarycenter P,?_⟩
    have h : (centeredSheets P).map (· + sheetBarycenter P) = P := by
      simp [centeredSheets,Sym.map_map]
    rw [he] at h
    refine h.symm.trans (Subtype.ext ?_)
    change Multiset.map (· + sheetBarycenter P) (Sym.replicate Q (0:Y)).val = _
    rw [Sym.val_replicate,Multiset.map_replicate,zero_add,Sym.val_replicate]
  rintro ⟨a,rfl⟩
  apply Subtype.ext
  change Multiset.map (fun y => y - sheetBarycenter (Sym.replicate Q a))
    (Sym.replicate Q a).val = _
  rw [sheetBarycenter_replicate,Sym.val_replicate,Multiset.map_replicate,
    sub_self,Sym.val_replicate]

variable [NeZero m]

theorem IsDirMinimizing.centered_ball (hmin : IsDirMinimizing Ω f)
    (hs : ball x r ⊆ (Ω : Set X)) :
    IsDirMinimizing ⟨ball x r,isOpen_ball⟩ (centeredSheets ∘ f) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    exact ((dls_minimizing_iff_centered (IsDLSLipschitzDomain.ball x r) isBounded_ball).mp
      (hmin.mono_bounded isBounded_ball hs)).1

/-- Lemma 3.23(a) on every open set, for the continuous representative. -/
theorem IsDirMinimizing.harmonic_barycenter (hmin : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) : HarmonicOnNhd (sheetBarycenter ∘ f) (Ω : Set X) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    intro x hx
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    obtain ⟨u,hu,he⟩ := dls_lemma_3_23_a (IsDLSLipschitzDomain.ball x r) isBounded_ball
      (hmin.mono_bounded isBounded_ball hs)
    have he' := Measure.eqOn_open_of_ae_eq he isOpen_ball
      (sheetBarycenter_lipschitz.continuous.comp_continuousOn (hc.mono hs)) hu.continuousOn
    have he'' : sheetBarycenter ∘ f =ᶠ[𝓝 x] u := mem_of_superset (ball_mem_nhds x hr) he'
    have hh := hu x (mem_ball_self hr)
    exact ⟨hh.1.congr_of_eventuallyEq he'',(laplacian_congr_nhds he'').trans hh.2⟩

private theorem centered_nonzero (hΩ : IsPreconnected (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω)
    (hy : ∃ y ∈ (Ω : Set X), centeredSheets (f y) ≠ o)
    (hr : 0 < r) (hs : ball x r ⊆ (Ω : Set X)) :
    ∃ y ∈ ball x r, (centeredSheets ∘ f) y ≠ o := by
  by_contra! hn
  obtain ⟨y,hy,hy'⟩ := hy
  let U := interior {w | (centeredSheets ∘ f) w = o}
  have hx : x ∈ U := mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds x hr) hn)
  apply hy'
  change y ∈ {w | (centeredSheets ∘ f) w = o}
  apply interior_subset
  apply hΩ.subset_of_closure_inter_subset (u:=U) isOpen_interior
    ⟨x,hs (mem_ball_self hr),hx⟩ _ hy
  rintro v ⟨hv,hv'⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen v hv'
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hv ε hε
  have hall : ball v ε ⊆ {w | (centeredSheets ∘ f) w = o} := by
    intro z hz
    by_contra he
    exact dls_no_open_zero isBounded_ball (hmin.centered_ball hsub)
      (centeredSheets_lipschitz.continuous.comp_continuousOn (hc.mono hsub))
      (convex_ball v ε).isPreconnected ⟨z,hz,he⟩
      (show w ∈ ball v ε from mem_ball'.mpr hw') hw
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds v hε) hall)

/-- DLS Proposition 3.22, reduction to the centered case. No boundedness
or regularity of the boundary of the connected open set is needed. -/
theorem dls_full_multiplicity_reduction (hΩ : IsPreconnected (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω) :
    (∃ ζ : X → Y, HarmonicOnNhd ζ (Ω : Set X) ∧
      ∀ y ∈ (Ω : Set X), f y = Sym.replicate Q (ζ y)) ∨
    (IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsFullMultiplicity Ω f) ∧
      dlsFullMultiplicity Ω f = {y | y ∈ (Ω : Set X) ∧ (centeredSheets ∘ f) y = o} ∧
      IsDLSCenteredMinimizer Ω (centeredSheets ∘ f)) := by
  by_cases hn : ∃ y ∈ (Ω : Set X), centeredSheets (f y) ≠ o
  · refine .inr ⟨dls_fullMultiplicity_closed hc,?_,
      centeredSheets_lipschitz.continuous.comp_continuousOn hc,
      fun y => sheetBarycenter_centered _,fun hs => hmin.centered_ball hs,
      fun hr hs => centered_nonzero hΩ hmin hc hn hr hs⟩
    ext y
    exact and_congr_right fun _ => (centeredSheets_eq_zero_iff _).symm
  push Not at hn
  refine .inl ⟨_,hmin.harmonic_barycenter hc,fun y hy => ?_⟩
  obtain ⟨a,ha⟩ := (centeredSheets_eq_zero_iff _).mp (hn y hy)
  rw [Function.comp_apply,ha,sheetBarycenter_replicate]

end LeanGeometry.QValued
