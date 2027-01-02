module

public import LeanGeometry.Ilmanen1995.WindowEmbedding
public import LeanGeometry.Ilmanen1995.LocalUnitSheets
import all LeanGeometry.Ilmanen1995.UnitComponentLimits
import all LeanGeometry.Ilmanen1995.LabeledMaterialCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint convergence of actual embedded components without center incidence -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology Metric ProperImmersedSurfaceSlice
open scoped ContDiff Manifold

local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [BorelSpace E] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {W : Measure (SurfaceVarifoldPoint E)} [W.Regular]
    {p : E} {θ : E → ℝ} {a η s : ℝ} {m N : ℕ}
    {V : Fin m → Measure (SurfaceVarifoldPoint E)}

public theorem HasEmbeddedComponentSequence.unit_sheets
    (h : HasEmbeddedComponentSequence X p a s η V)
    (hsum : IsLocalComponentSum W V (ball p s))
    (hθ : HasIntegralPlaneTangents W θ)
    (hv : VagueMeasureTendsto (fun n ↦ (X n).varifold) atTop W)
    (he : ∀ R, 0 < R → Tendsto (fun n ↦ (X n).defectEnergy 1 R) atTop (𝓝 0))
    (hs : 0 < s) (hη : 0 < η) (hsmall : m*η < 1) :
    HasLocalUnitSheets W θ p s η V := by
  obtain ⟨_,φ,t,A,hφ,ht,hl,hA,hc⟩ := h
  have hv' := hv.comp hφ.tendsto_atTop
  have he' := fun R hR ↦ (he R hR).comp hφ.tendsto_atTop
  have hh := fun {z : E} ↦ count_limits (z := z) (X := X ∘ φ) (t := t) (A := A)
    hl ht hv' he' hc hsum hθ hη hsmall (fun i j ↦ (hA i j).2)
  refine ⟨hs,hsum,fun j ↦ ⟨fun _ hz _ hr ↦ ?_, IsComponentLabeling.weak_limit
    (X := X ∘ φ) (A := A) hl ht hv' he' j (hc j),
    fun z hz hj ↦ (hh hz (hsum.support_subset j hj)).2.2 j hj⟩,
    fun z hz ↦ ⟨⟨fun hz' ↦ (hh hz hz').1, fun ⟨j,hj⟩ ↦ hsum.support_subset j hj⟩,
      fun hz' ↦ (hh hz hz').2.1⟩⟩
  exact HasEmbeddedComponentSequence.mass_le
    (X := X) (V := V) (a := a) (s := s)
    ⟨hsum.1,φ,t,A,hφ,ht,hl,hA,hc⟩ hη j hz hr

omit [SecondCountableTopology M] [IsManifold IP ∞ M] [T2Space M] in
/-- A common limit radius, a fixed number of components and a single
strictly increasing index map for their position–plane measures. -/
public theorem exists_joint_window_sequence {F : Set ℝ} (hF : IsCompact F)

    (hv : VagueMeasureTendsto (fun n ↦ (X n).varifold) atTop W)
    (h : ∀ᶠ n in atTop, ∃ u ∈ F, ∃ m ≤ N, (X n).IsWindowCut p a (a*u) η m) :
    ∃ u ∈ F, ∃ m ≤ N, ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
      HasEmbeddedComponentSequence X p a (a*u) η V ∧ IsLocalComponentSum W V (ball p (a*u)) := by
  have hex : ∃ j : Fin (N+1), ∃ᶠ n in atTop, ∃ u ∈ F, (X n).IsWindowCut p a (a*u) η j.val := by
    by_contra! hn
    obtain ⟨n,⟨u,hu,m,hm,hc⟩,h'⟩ := (h.and (eventually_all.mpr hn)).exists
    exact h' ⟨m,Nat.lt_succ_of_le hm⟩ u hu hc
  obtain ⟨j,hj⟩ := hex
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hj
  choose t ht hcut using hφ'
  obtain ⟨u,hu,τ,hτ,hlim⟩ := hF.tendsto_subseq ht
  have hrad := hlim.const_mul a
  choose A hA using fun n ↦ label_cut (hcut n).1
  obtain ⟨ψ,V,R,hψ,hV,hR,hc,heq,hzero⟩ :=
    IsComponentLabeling.exists_joint_limit (X := X ∘ (φ ∘ τ))
      (t := fun n ↦ a*t (τ n)) (A := A ∘ τ) (fun n ↦ hA (τ n)) hrad
      (hv.comp (hφ.comp hτ).tendsto_atTop)
  refine ⟨u,hu,j.val,Nat.le_of_lt_succ j.isLt,V,⟨hV,φ ∘ (τ ∘ ψ),fun n ↦ a*t (τ (ψ n)),
    A ∘ (τ ∘ ψ),hφ.comp (hτ.comp hψ),hrad.comp hψ.tendsto_atTop,
    fun n ↦ hA (τ (ψ n)),?_,hc⟩,hV,R,hR,heq,hzero⟩
  intro n l
  obtain ⟨_,e,he⟩ := hA (τ (ψ n))
  have hb := (hcut (τ (ψ n))).2 (e l)
  rw [← he l] at hb
  exact hb

end LeanGeometry.Ilmanen1995
