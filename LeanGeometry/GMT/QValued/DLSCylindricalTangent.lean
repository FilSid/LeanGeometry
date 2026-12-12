module

public import LeanGeometry.GMT.QValued.DLSNonvanishing
public import LeanGeometry.GMT.QValued.DLSCylindricalBlowup
public import LeanGeometry.GMT.QValued.DLSBlowupGeneral
import LeanGeometry.GMT.QValued.LipschitzSobolev

/-!
# Entire normalized cylindrical tangents at interior zeros

DLS Lemma 3.24(a) and the translation invariance in (b).
The only nonvanishing assumption on the original minimizer is positive
energy on the full ball.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {f g : Source m → Sym (Source n) Q}
  {x z : Source m} {ρ : ℕ → ℝ} {R α β : ℝ}
local notation "X" => Source m
local notation "Y" => Source n
local notation "Z" => Sym (Source n) Q
local notation "𝓝₊" => 𝓝[>] (0:ℝ)
variable {Ω : Opens (Source m)}

/-- At a fixed point, each locally uniform limit is a normalized tangent,
with the same homogeneity exponent for all possible sequences. -/
theorem HasDLSBlowupLimit.tangent (h : HasDLSBlowupLimit f z β) (hρ : Tendsto ρ atTop 𝓝₊)
    (ht : TendstoLocallyUniformly (fun j => dlsBlowup f z (ρ j)) g atTop) :
    IsDLSTangent g β := by
  obtain ⟨d,u,hd,hu,ht'⟩ := h.2 ρ hρ
  have he : g = u := by
    funext y
    have h₁ := tendstoLocallyUniformly_iff_forall_isCompact.mp ht {y} isCompact_singleton
    have h₂ := tendstoLocallyUniformly_iff_forall_isCompact.mp hu {y} isCompact_singleton
    exact tendsto_nhds_unique ((h₁.tendsto_at (mem_singleton y)).comp hd.tendsto_atTop)
      (h₂.tendsto_at (mem_singleton y))
  exact he.symm ▸ ht'

/-- Nontriviality from positive energy, with no pointwise assumptions on the map. -/
theorem HasDirichletEnergy.exists_nonzero (hb : IsBounded (Ω : Set X)) {D : ℝ}
    (hf : HasDirichletEnergy Ω f D) (hp : 0 < D) : ∃ y ∈ (Ω : Set X), f y ≠ Sym.replicate Q 0 := by
  by_contra! hn
  have he : f =ᵐ[volume.restrict (Ω : Set X)] fun _ => Sym.replicate Q 0 :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono hn
  obtain ⟨_,h⟩ := memMetricSobolev_of_lipschitz (Ω : Set X) Ω.isOpen hb (K:=0)
    (u:=fun _ => Sym.replicate Q (0:Y)) (fun _ _ => by simp [matchingDist_self]) 2 one_le_two
  have hd := (hf.congr_ae he).le_bound_integral h
  exact hp.not_ge (by simpa using hd)

variable [NeZero m] [NeZero Q] [NeZero n]

/-- Blow-up theorem at every zero of a nontrivial minimizer on a connected
bounded domain. Positivity of the energy at small scales follows internally. -/
theorem dls_blowup_at_zero (hm : 2 ≤ m) (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hc : ContinuousOn f Ω)
    (hΩ : IsPreconnected (Ω : Set X))
    (hy : ∃ y ∈ (Ω : Set X), f y ≠ Sym.replicate Q 0)
    (hx : x ∈ (Ω : Set X)) (hz : f x = Sym.replicate Q 0) :
    ∃ α : ℝ, 0 < α ∧ HasDLSBlowupLimit f x α := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  exact dls_theorem_3_19 hm (hmin.mono (U:=⟨ball x r,isOpen_ball⟩) hb hs)
    (hc.mono hs) hr hz (fun _ hu => dls_ball_energy_pos_connected hb hmin hc hs hΩ hz hy hu)

/-- Cylindrical blow-up in any direction z. At z equal to e₁/2 this
gives precisely the axial zero and invariance asserted in Lemma 3.24. -/
theorem dls_cylindrical_blowup (hm : 2 ≤ m)
    (hmin : IsDirMinimizing ⟨ball (0:X) R,isOpen_ball⟩ f) (hc : ContinuousOn f (ball (0:X) R))
    (hh : IsDLSHomogeneous f 0 R α) (hD : 0 < dlsBallEnergy f 0 R)
    (hz : z ∈ ball (0:X) R) (hf : f z = Sym.replicate Q 0) :
    ∃ β : ℝ, 0 < β ∧ HasDLSBlowupLimit f z β ∧
      ∀ (ρ : ℕ → ℝ) (g : X → Z), Tendsto ρ atTop 𝓝₊ →
        TendstoLocallyUniformly (fun j => dlsBlowup f z (ρ j)) g atTop →
        IsDLSTangent g β ∧ (∀ s : ℝ, g (s • z) = Sym.replicate Q 0) ∧
          ∀ (y : X) (s : ℝ), g (y + s • z) = g y := by
  have hy := hmin.sobolev.hasBallEnergy.exists_nonzero
    (Ω:=⟨ball (0:X) R,isOpen_ball⟩) isBounded_ball hD
  obtain ⟨β,hβ,h⟩ := dls_blowup_at_zero hm isBounded_ball hmin hc
    (convex_ball (0:X) R).isPreconnected hy hz hf
  refine ⟨β,hβ,h,fun ρ g hρ ht => ?_⟩
  have hg := h.tangent hρ ht
  have hi := dls_blowup_invariant hh hz hρ hg.continuous ht
  exact ⟨hg,fun s => by simpa only [zero_add,hg.center] using hi 0 s,hi⟩

end LeanGeometry.QValued
