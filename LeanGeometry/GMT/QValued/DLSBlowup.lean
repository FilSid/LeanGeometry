module

public import LeanGeometry.GMT.QValued.DLSBlowupTangent
public import LeanGeometry.GMT.QValued.DLSEnergyDecayRegularity
import LeanGeometry.GMT.QValued.DLSIntrinsicMetricData
import LeanGeometry.GMT.QValued.DLSFixedTraceClass
import LeanGeometry.GMT.QValued.DLSJoin

/-! # DLS Theorem 3.19 from radial energy decay, and the planar result -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {α β : ℝ}
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {u : ℕ → Source m → Sym (Source n) Q}

variable {ρ : ℕ → ℝ}
local notation "γ" => ((m:ℝ)-2+2*α)

theorem IsSobolevBound.congr_ae {A : Set X} {p : ℝ≥0∞} {b : Fin m → X → ℝ}
    (hf : IsSobolevBound A p f b) (he : f =ᵐ[volume.restrict A] g) :
    IsSobolevBound A p g b := by
  refine ⟨hf.1,fun P => ?_⟩
  have h : (fun z => matchingDist (f z) P) =ᵐ[volume.restrict A]
      (fun z => matchingDist (g z) P) := he.fun_comp (fun Z => matchingDist Z P)
  refine ⟨(hf.2 P).1.ae_eq h,fun j => ?_⟩
  obtain ⟨v,hv,hd,hle⟩ := (hf.2 P).2 j
  exact ⟨v,hv,hd.congr_ae h EventuallyEq.rfl,hle⟩

theorem HasDirichletEnergy.congr_ae {A : Set X} {D : ℝ}
    (hf : HasDirichletEnergy A f D) (he : f =ᵐ[volume.restrict A] g) :
    HasDirichletEnergy A g D := by
  obtain ⟨_,b,hb,hD⟩ := hf
  have hh := hb.1.congr_ae he
  exact ⟨hh.memMetric (by norm_num),b,⟨hh,fun c hc => hb.2 c (hc.congr_ae he.symm)⟩,hD⟩

theorem IsDirMinimizing.congr_ae (hf : IsDirMinimizing Ω f) (he : f =ᵐ[μΩ] g) :
    IsDirMinimizing Ω g := by
  obtain ⟨D,hD,hbest⟩ := hf
  exact ⟨D,hD.congr_ae he,fun v e hv ht => hbest v e hv
    (ht.trans (SameSobolevTrace.of_ae_eq he.symm))⟩

/-- One frequency limit works for all choices of shrinking positive scales.
Sequences are not required to be monotone. -/
@[expose] def HasDLSBlowupLimit (f : X → Sym (Source n) Q) (x : X) (α : ℝ) : Prop :=
  Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α) ∧
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop 𝓝₊ →
    ∃ (d : ℕ → ℕ) (g : X → Sym (Source n) Q), StrictMono d ∧
      TendstoLocallyUniformly (fun j => dlsBlowup f x (ρ (d j))) g atTop ∧ IsDLSTangent g α

variable [NeZero n] [NeZero Q]

/-- Theorem 3.19 on any ball, with the radial estimate (3.23) used
for the local Hölder bound and a positive lower bound on the frequency. -/
theorem dls_theorem_3_19_of_radial_inequality [NeZero m] (hm : 2 ≤ m)
    (hβ : 0 < β) (hd : ∀ {c : X} {s : ℝ} {g : X → Sym (Source n) Q},
      IsDirMinimizing ⟨ball c s,isOpen_ball⟩ g → DLSRadialInequality ⟨ball c s,isOpen_ball⟩ g β)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ β ≤ α ∧ HasDLSBlowupLimit f x α := by
  obtain ⟨a,ha,hi⟩ := dls_positive_frequency_limit hmin hc hR hz hβ (hd hmin) hD
  have hp := hβ.trans_le ha
  refine ⟨a,hp,ha,hi,fun ρ hρ => ?_⟩
  obtain ⟨d,g,hmono,hg,ht⟩ := dlsBlowup_compact hm hmin hc hR hz hD hp hi hβ
    (fun hg => hd hg) hρ
  exact ⟨d,g,hmono,ht,dlsBlowup_tangent hm hmin hc hR hz hD hp hi
    (hρ.comp hmono.tendsto_atTop) hg ht⟩

/-- Representative-independent version for Sobolev maps: both the center
condition and the blow-ups refer to the canonical continuous representative. -/
theorem dls_representative_blowup_of_radial_inequality [NeZero m] (hm : 2 ≤ m)
    (hβ : 0 < β) (hd : ∀ {c : X} {s : ℝ} {g : X → Sym (Source n) Q},
      IsDirMinimizing ⟨ball c s,isOpen_ball⟩ g → DLSRadialInequality ⟨ball c s,isOpen_ball⟩ g β)
    (hmin : IsDirMinimizing V f) (hR : 0 < R) (hz : dlsEssentialRep f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ β ≤ α ∧ HasDLSBlowupLimit (dlsEssentialRep f) x α := by
  obtain ⟨he,hc,-⟩ := dls_theorem_0_9_of_radial_inequality hβ hmin.sobolev (hd hmin)
  refine dls_theorem_3_19_of_radial_inequality hm hβ hd (hmin.congr_ae he) hc hR hz ?_
  intro r hr
  have hs : ball x r ⊆ (V : Set X) := ball_subset_ball hr.2.le
  have h := (hmin.sobolev.mono hs).hasBallEnergy.congr_ae
    (ae_restrict_of_ae_restrict_of_subset hs he)
  rw [h.dlsBallEnergy_eq]
  exact hD r hr

/-- The full planar theorem, with the explicit lower bound α ≥ 1/Q. -/
theorem dls_theorem_3_19_planar {f : Source 2 → Sym (Source n) Q} {x : Source 2}
    (hmin : IsDirMinimizing ⟨ball x R,isOpen_ball⟩ f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, 0 < α ∧ 1 / (Q:ℝ) ≤ α ∧ HasDLSBlowupLimit f x α := by
  have hQ := NeZero.pos Q
  exact dls_theorem_3_19_of_radial_inequality (m := 2) le_rfl
    (show 0 < 1 / (Q:ℝ) by positivity) (fun h => h.planar_radial_inequality isBounded_ball)
    hmin hc hR hz hD

end LeanGeometry.QValued
