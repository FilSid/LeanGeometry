module

public import LeanGeometry.GMT.QValued.DLSDirichlet
import LeanGeometry.GMT.QValued.DLSProbeSobolev
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-! # Continuous boundary values and the variational trace class

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definition 0.7 and Theorem 0.8 (p. 4). On any bounded open set, equality
of the continuous representatives on the frontier implies equality of
the variational Sobolev traces. The resulting comparison requires continuous
extensions for the datum and competitor only. The minimizer has the
prescribed trace in the variational sense.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Bornology Set TauCeti
attribute [local instance] matchingMetric

variable {m Q : ℕ} {Ω : Opens (Source m)} {E : Type*} [NormedAddCommGroup E]
  {f g f' g' F : Source m → Sym E Q} {D e : ℝ}

/-- Pointwise equality of the boundary values of continuous extensions gives
zero variational trace for the difference of each pair of distance probes.
The original representatives can be arbitrary on null sets inside Ω. -/
theorem sameSobolevTrace_of_continuousOn_closure (hΩ : IsBounded (Ω : Set (Source m)))
    (hf : MemMetricSobolev Ω 2 f) (hg : MemMetricSobolev Ω 2 g)
    (hfc : ContinuousOn f' (closure (Ω : Set (Source m))))
    (hgc : ContinuousOn g' (closure (Ω : Set (Source m))))
    (hfe : f =ᵐ[volume.restrict (Ω : Set (Source m))] f')
    (hge : g =ᵐ[volume.restrict (Ω : Set (Source m))] g')
    (hb : EqOn f' g' (frontier (Ω : Set (Source m)))) :
    SameSobolevTrace Ω f g := by
  apply (sameSobolevTrace_iff_probe_sub_mem hf hg).mpr
  intro T
  have h₁ : ContinuousOn (fun x => matchingDist (f' x) T) (closure (Ω : Set (Source m))) :=
    (LipschitzWith.dist_left T).continuous.comp_continuousOn hfc
  have h₂ : ContinuousOn (fun x => matchingDist (g' x) T) (closure (Ω : Set (Source m))) :=
    (LipschitzWith.dist_left T).continuous.comp_continuousOn hgc
  apply W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) hΩ (h₁.sub h₂)
  · intro x hx
    exact sub_eq_zero.mpr (congrArg (fun s => matchingDist s T) (hb hx))
  · rw [← W1p.valueL_apply,map_sub]
    have he₁ := (dlsProbeW1p_value hf T).trans (hfe.fun_comp (fun s => matchingDist s T))
    have he₂ := (dlsProbeW1p_value hg T).trans (hge.fun_comp (fun s => matchingDist s T))
    exact (Lp.coeFn_sub _ _).trans (he₁.sub he₂)

/-- A minimizer with datum g has energy at most that of any Sobolev
competitor sharing the pointwise boundary values of the datum. -/
theorem IsDirMinimizing.le_of_continuous_boundary (hΩ : IsBounded (Ω : Set (Source m)))
    (hmin : IsDirMinimizing Ω F) (hD : HasDirichletEnergy Ω F D)
    (ht : SameSobolevTrace Ω F g) (hg : MemMetricSobolev Ω 2 g)
    (hgc : ContinuousOn g' (closure (Ω : Set (Source m))))
    (hge : g =ᵐ[volume.restrict (Ω : Set (Source m))] g')
    (he : HasDirichletEnergy Ω f e)
    (hfc : ContinuousOn f' (closure (Ω : Set (Source m))))
    (hfe : f =ᵐ[volume.restrict (Ω : Set (Source m))] f')
    (hb : EqOn f' g' (frontier (Ω : Set (Source m)))) :
    D ≤ e := by
  obtain ⟨D',hD',hm⟩ := hmin
  have hfg := sameSobolevTrace_of_continuousOn_closure hΩ he.1 hg hfc hgc hfe hge hb
  exact (hD.unique hD').trans_le (hm f e he (hfg.trans ht.symm))

/-- The variational Dirichlet minimizer for continuous boundary data
compares with every continuous Sobolev competitor taking those values.
No regularity of the frontier or scalar trace operator is assumed. -/
theorem dls_dirichlet_exists_continuous_boundary [NeZero m]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hΩ : IsBounded (Ω : Set (Source m)))
    (hg : MemMetricSobolev Ω 2 g)
    (hgc : ContinuousOn g' (closure (Ω : Set (Source m))))
    (hge : g =ᵐ[volume.restrict (Ω : Set (Source m))] g') :
    ∃ (F : Source m → Sym E Q) (D : ℝ),
      SameSobolevTrace Ω F g ∧ IsDirMinimizing Ω F ∧ HasDirichletEnergy Ω F D ∧
      ∀ (v v' : Source m → Sym E Q) (e : ℝ),
        HasDirichletEnergy Ω v e → ContinuousOn v' (closure (Ω : Set (Source m))) →
        v =ᵐ[volume.restrict (Ω : Set (Source m))] v' →
        EqOn v' g' (frontier (Ω : Set (Source m))) → D ≤ e := by
  obtain ⟨F,_,ht,hm⟩ := dls_dirichlet_exists hΩ hg
  let D := hm.choose
  have hD : HasDirichletEnergy Ω F D := hm.choose_spec.1
  refine ⟨F,D,ht,hm,hD,fun _ _ _ he hc ha hb => ?_⟩
  exact hm.le_of_continuous_boundary hΩ hD ht hg hgc hge he hc ha hb

end LeanGeometry.QValued
