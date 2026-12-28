module

public import LeanGeometry.Bridges.Kahler.ProjectionMass
public import LeanGeometry.Geometry.Kahler.ProjectionShellData
import LeanGeometry.Geometry.Kahler.MixedPerturbation

/-! # Mass for an arbitrary tuple of regular functions

The chosen tuple can be highly degenerate over the singular set.
Perturb an auxiliary tuple, apply the shell estimate to each of
the finitely many projections, then use multilinearity.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Local integrability is preserved on passing from the perturbed
projections to the requested tuple. -/
theorem integrableAtFilter_of_projection_shells (hw : IsPositiveForm w)
    {Y : Type*} [TopologicalSpace Y] {j : X → Y} (hj : Topology.IsInducing j) {y : Y}
    {d : ℕ} (p : Y → Fin d → ℂ) (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Y → Fin n → ℂ) (hu : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (hs : ∃ (v : Y → Fin n → ℂ) (t : ℝ), 0 < t ∧ ∀ r : Fin n → Fin 3,
      HasProjectionShell p j y (fun z i ↦ v z i + ((t : ℂ) * ![1,-1,0] (r i)) * u z i))
    (f : FunR) (hf : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      (metricMatrix (ddC _ X f) e z).PosSemidef) :
    IntegrableAtFilter (mixedDensity w
      (Fin.cons (ddC _ X f) (fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) hu i))))
      (comap j (𝓝 y)) μ(w,hw) := by
  obtain ⟨v,t,ht,hr⟩ := hs
  let U (r : Fin n → Fin 3) (z : Y) (i : Fin n) :=
    v z i + ((t : ℂ) * ![1,-1,0] (r i)) * u z i
  let g (r : Fin n → Fin 3) := smoothProjectionSq (U r ∘ j) (hr r).2.1
  refine integrableAtFilter_mixedDensity_of_perturbations w (ddC _ X f)
    (v ∘ j) (u ∘ j) t ht.ne' (smoothProjectionSq _ hu) (smoothProjectionSq_apply _ hu) g
    (fun _ _ _ ↦ rfl) ?_
  intro r
  obtain ⟨hc,ha,⟨P,hP,hz⟩,ζ,ρ,C,hζ,_,hk,_,hζ₁,hρ,_,hρ₀,hρ₁,hC,hsep⟩ := hr r
  exact hw.integrableAtFilter_projection hj (U r) hc ha P hP hz (ζ ∘ p)
    (contMDiff_comp_projection (p ∘ j) ζ hζ hp) hk hζ₁ ρ hρ (fun z ↦ (hρ₀ z).1)
    hρ₁ hC hsep f hf

end LeanGeometry.Kahler.IsPositiveForm
