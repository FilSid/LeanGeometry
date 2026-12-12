module

public import LeanGeometry.GMT.QValued.DLSPlanarCollapse
public import LeanGeometry.GMT.QValued.DLSRegularity
import LeanGeometry.GMT.QValued.MatchingTopology

/-! # DLS Theorem 0.11. Regularity of a separated unordered union -/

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


variable {U V : Set (Source m)}

/-- An a.e. enumeration by continuous labels agrees everywhere with
the continuous representative on an open set. -/
theorem dls_continuous_labels (ho : IsOpen U) (hc : ContinuousOn f U)
    {v : Fin Q → X → Y} (hv : ∀ i, ContinuousOn (v i) U)
    (h : ∀ᵐ y ∂volume.restrict U,
      (List.ofFn (fun i => v i y) : Multiset Y) = (f y).val) :
    ∀ y ∈ U, (List.ofFn (fun i => v i y) : Multiset Y) = (f y).val := by
  let u (y : X) (i : Fin Q) := v i y
  let F (a : Fin Q → Y) := unorderedTuple a
  have hF : Continuous F := forgetLabels_lipschitz.continuous.comp (PiLp.continuous_toLp 2 _)
  have hc' : ContinuousOn (F ∘ u) U := hF.comp_continuousOn (continuousOn_pi.mpr hv)
  have he : F ∘ u =ᵐ[volume.restrict U] f := h.mono fun _ hy => Subtype.ext hy
  exact fun _ hy => congrArg Subtype.val (Measure.eqOn_open_of_ae_eq he ho hc' hc hy)

/-- Continuous version of Definition 0.10 with pointwise labels. -/
theorem IsDLSRegularAt.labels (h : IsDLSRegularAt U f x) (hc : ContinuousOn f U) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∃ u : Fin Q → X → Y,
    (∀ i, AnalyticOnNhd ℝ (u i) W) ∧
    (∀ y ∈ W, (List.ofFn (fun i => u i y) : Multiset Y) = (f y).val) ∧
    ∀ i j, EqOn (u i) (u j) W ∨ ∀ y ∈ W, u i y ≠ u j y := by
  obtain ⟨W,hW,hx,hs,u,hu,he,hd⟩ := h
  exact ⟨W,hW,hx,hs,u,hu,dls_continuous_labels hW (hc.mono hs)
    (fun i => (hu i).continuousOn) he,hd⟩

theorem IsDLSRegularAt.mono (h : IsDLSRegularAt U f x) (hs : U ⊆ V) :
    IsDLSRegularAt V f x := by
  obtain ⟨W,hW,hx,hw,hu⟩ := h
  exact ⟨W,hW,hx,hw.trans hs,hu⟩

private theorem mem_label {P : Z} {v : Fin Q → Y}
    (h : (List.ofFn v : Multiset Y) = P.val) (i : Fin Q) : v i ∈ P := by
  change v i ∈ P.val
  rw [h.symm,Multiset.mem_coe]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

variable {u : Source m → Sym (Source n) K} {v : Source m → Sym (Source n) L}

/-- The separation is only required at points of the original open
set. Analytic labels can be concatenated on a common neighborhood. -/
theorem IsDLSRegularAt.join (hu : IsDLSRegularAt U u x) (hv : IsDLSRegularAt U v x)
    (cu : ContinuousOn u U) (cv : ContinuousOn v U) (hk : K + L = Q)
    (he : ∀ y ∈ U, (u y).val + (v y).val = (f y).val)
    (hd : ∀ y ∈ U, ∀ a ∈ u y, ∀ b ∈ v y, a ≠ b) : IsDLSRegularAt U f x := by
  subst Q
  obtain ⟨W,hW,hx,hs,a,ha,ea,da⟩ := hu.labels cu
  obtain ⟨T,hT,hx',hs',b,hb,eb,db⟩ := hv.labels cv
  let w := Fin.append a b
  have sep (i j) (y : X) (hy : y ∈ W ∩ T) : a i y ≠ b j y :=
    hd y (hs hy.1) _ (mem_label (ea y hy.1) i) _ (mem_label (eb y hy.2) j)
  refine ⟨W ∩ T,hW.inter hT,⟨hx,hx'⟩,(inter_subset_left.trans hs),w,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa only [w,Fin.append_left] using (ha i).mono (inter_subset_left (t:=T))
    | right j => simpa only [w,Fin.append_right] using (hb j).mono (inter_subset_right (s:=W))
  · filter_upwards [ae_restrict_mem (hW.inter hT).measurableSet] with y hy
    rw [List.ofFn_add,← Multiset.coe_add]
    change (List.ofFn (fun i => w (i.castAdd L) y) : Multiset Y) +
      (List.ofFn (fun j => w (j.natAdd K) y) : Multiset Y) = _
    simp only [w,Fin.append_left,Fin.append_right,ea y hy.1,eb y hy.2,he y (hs hy.1)]
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [w,Fin.append_left,Fin.append_right]
  · rename_i i j
    exact (da i j).imp (fun h => h.mono inter_subset_left) (fun h y hy => h y hy.1)
  · rename_i i j
    exact .inr (sep i j)
  · rename_i i j
    exact .inr fun y hy => (sep j i y hy).symm
  · rename_i i j
    exact (db i j).imp (fun h => h.mono inter_subset_right) (fun h y hy => h y hy.2)

/-- The singular set of a separated union is contained in the union of
the singular sets. -/
theorem dls_singularSet_join_subset (cu : ContinuousOn u U) (cv : ContinuousOn v U)
    (hk : K + L = Q) (he : ∀ y ∈ U, (u y).val + (v y).val = (f y).val)
    (hd : ∀ y ∈ U, ∀ a ∈ u y, ∀ b ∈ v y, a ≠ b) (hs : U ⊆ V) :
    dlsSingularSet V f ∩ U ⊆ dlsSingularSet U u ∪ dlsSingularSet U v := by
  rintro y ⟨⟨_,hn⟩,hy⟩
  by_cases hu : IsDLSRegularAt U u y
  · exact .inr ⟨hy,fun hv => hn ((hu.join hv cu cv hk he hd).mono hs)⟩
  exact .inl ⟨hy,hu⟩

end LeanGeometry.QValued
