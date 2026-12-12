module

public import LeanGeometry.GMT.QValued.DLSSingularSplit
public import LeanGeometry.GMT.QValued.DLSCollapseDimension
public import LeanGeometry.GMT.QValued.DLSHarmonicAnalytic
import LeanGeometry.GMT.QValued.DLSInteriorRegularity
import LeanGeometry.GMT.QValued.DLSEnergyDecayLocal
import Mathlib.Topology.Compactness.Lindelof

/-! # DLS Theorem 0.11. Induction on the multiplicity -/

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


/-- One induction deals with both countability and Hausdorff
dimension, using the same countable cover off the collapsed locus. -/
private def sizeBound (d : Option ℝ≥0∞) (S : Set X) : Prop :=
  match d with
  | none => S.Countable
  | some a => dimH S ≤ a

variable {d : Option ℝ≥0∞} {S T : Set (Source m)}

private theorem sizeBound.mono (h : sizeBound d T) (hs : S ⊆ T) : sizeBound d S := by
  cases d with
  | none => exact Set.Countable.mono hs h
  | some a => exact (dimH_mono hs).trans h

private theorem sizeBound.union (h : sizeBound d S) (h' : sizeBound d T) :
    sizeBound d (S ∪ T) := by
  cases d with
  | none => exact Set.Countable.union h h'
  | some a => exact (dimH_union _ _).trans_le (max_le h h')

private theorem sizeBound.empty : sizeBound d (∅ : Set X) := by
  cases d <;> simp [sizeBound]

private theorem sizeBound.local (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, sizeBound d (S ∩ U)) :
    sizeBound d S := by
  choose U hu he using h
  obtain ⟨c,hc,hs⟩ := IsLindelof.of_coe.elim_nhds_subcover' U hu
  let F (x : S) := S ∩ U x x.property
  have ht : S ⊆ ⋃ x ∈ c, F x := by
    intro x hx
    obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨u,hu,hx,hx'⟩
  apply sizeBound.mono _ ht
  cases d with
  | none => exact hc.biUnion fun x _ => he x x.property
  | some a =>
    rw [sizeBound,dimH_bUnion hc]
    exact iSup₂_le fun x _ => he x x.property

variable [NeZero m] [hQ : NeZero Q]

/-- Induction on connected domains. The two factors live on balls,
so no connectedness assertion for the complement of Σ_{Q,f} enters. -/
private theorem connected_induction
    (hfull : ∀ {k : ℕ} [NeZero k] {U : Opens X} {u : X → Sym Y k},
      IsPreconnected (U : Set X) → IsDirMinimizing U u → ContinuousOn u U →
        (∃ ζ : X → Y, HarmonicOnNhd ζ (U : Set X) ∧
          ∀ y ∈ (U : Set X), u y = Sym.replicate k (ζ y)) ∨
          sizeBound d (dlsFullMultiplicity U u))
    (hΩ : IsPreconnected (Ω : Set X)) (hmin : IsDirMinimizing Ω f)
    (hc : ContinuousOn f Ω) : sizeBound d (dlsSingularSet Ω f) := by
  induction Q using Nat.strong_induction_on generalizing Ω hQ with
  | ind Q ih =>
    rcases hfull hΩ hmin hc with ⟨ζ,hζ,he⟩|hf
    · rw [dls_singularSet_replicate_eq_empty Ω.isOpen hζ he]
      exact sizeBound.empty
    let S := dlsSingularSet Ω f \ dlsFullMultiplicity Ω f
    have hS : sizeBound d S := by
      apply sizeBound.local
      rintro x ⟨⟨hx,_⟩,hn⟩
      obtain ⟨r,hr,hs,K,L,hK,hL,hk,u,v,cu,cv,hu,hv,he,hd⟩ := hmin.local_split hc hx hn
      let : NeZero K := ⟨hK.ne'⟩
      let : NeZero L := ⟨hL.ne'⟩
      have hU := (convex_ball x r).isPreconnected
      have h₁ := ih K (by omega) hU hu cu
      have h₂ := ih L (by omega) hU hv cv
      refine ⟨ball x r,ball_mem_nhds _ hr,(h₁.union h₂).mono ?_⟩
      exact fun _ hy => dls_singularSet_join_subset cu cv hk he hd hs ⟨hy.1.1,hy.2⟩
    refine (hS.union hf).mono ?_
    intro x hx
    by_cases h : x ∈ dlsFullMultiplicity Ω f
    · exact .inr h
    exact .inl ⟨hx,h⟩

variable [NeZero n]

/-- Pass from connected open balls to the full open domain and from
an arbitrary Sobolev map to its continuous interior representative. -/
private theorem singular_induction (hm : 2 ≤ m)
    (hfull : ∀ {k : ℕ} [NeZero k] {U : Opens X} {u : X → Sym Y k},
      IsPreconnected (U : Set X) → IsDirMinimizing U u → ContinuousOn u U →
        (∃ ζ : X → Y, HarmonicOnNhd ζ (U : Set X) ∧
          ∀ y ∈ (U : Set X), u y = Sym.replicate k (ζ y)) ∨
          sizeBound d (dlsFullMultiplicity U u))
    (hmin : IsDirMinimizing Ω f) : sizeBound d (dlsSingularSet Ω f) := by
  obtain ⟨_,_,hh⟩ := dls_theorem_0_9_fixed_target m n Q hm
  obtain ⟨he,hc,_⟩ := hh hmin
  rw [dlsSingularSet_congr he]
  apply sizeBound.local
  rintro x ⟨hx,_⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp Ω.isOpen _ hx
  have hu := (hmin.congr_ae he).mono_bounded (U:=⟨ball x r,isOpen_ball⟩) isBounded_ball hs
  have hd := connected_induction hfull (convex_ball x r).isPreconnected hu (hc.mono hs)
  refine ⟨ball x r,ball_mem_nhds _ hr,hd.mono ?_⟩
  rintro y ⟨⟨_,hn⟩,hy⟩
  exact ⟨hy,fun h => hn (h.mono hs)⟩

omit [NeZero m] in
/-- DLS Theorem 0.11, planar case. No connectedness, boundedness, or
prior choice of representative is needed. -/
theorem dls_theorem_0_11_planar {Ω : Opens (Source 2)} {f : Source 2 → Z}
    (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → Source 2) ⁻¹' dlsSingularSet Ω f) ∧
      (dlsSingularSet Ω f).Countable := by
  refine ⟨dls_singularSet_relatively_closed _ _,singular_induction (d:=none)
    le_rfl ?_ hmin⟩
  intro k hk U u hU hm hc
  rcases dls_proposition_3_22_planar hU hm hc with h|⟨_,hd,_⟩
  · exact .inl h
  exact .inr (IsLindelof.of_coe.countable_of_isDiscrete hd)

/-- Theorem 0.11. The singular set is relatively closed, countable
in the plane, and of Hausdorff dimension at most m−2 in every
dimension m ≥ 2. -/
theorem dls_theorem_0_11 (hm : 2 ≤ m) (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → X) ⁻¹' dlsSingularSet Ω f) ∧
      (m = 2 → (dlsSingularSet Ω f).Countable) ∧
      dimH (dlsSingularSet Ω f) ≤ (m:ℝ≥0∞) - 2 := by
  refine ⟨dls_singularSet_relatively_closed _ _,?_,
    singular_induction (d:=some ((m:ℝ≥0∞)-2)) hm ?_ hmin⟩
  · rintro rfl
    exact (dls_theorem_0_11_planar hmin).2
  intro k hk U u hU hmin' hc
  exact (dls_proposition_3_22 hm hU hmin' hc).imp_right fun h => h.2

end LeanGeometry.QValued
