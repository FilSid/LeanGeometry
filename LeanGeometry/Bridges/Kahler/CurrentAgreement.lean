module

public import LeanGeometry.Bridges.Kahler.AffineRepresentative
public import LeanGeometry.Bridges.Kahler.CurrentPotential
import LeanGeometry.Bridges.Kahler.AffineClosed
import LeanGeometry.Bridges.Kahler.RegularPotential
import LeanGeometry.Bridges.Kahler.VolumeRepresentative
import LeanGeometry.Bridges.Kahler.TestLocality

/-! # Identifying the given current on the whole affine variety

The hypothesis on the original current is local. Each bounded
potential satisfies the distributional equation on the regular
charts. No regularity of that potential is assumed at the singular
points. The conclusion uses all compact ambient coefficient tests.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Filter Set Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology Distributions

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

variable {Y R : Type*} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [CommRing R] [Algebra ℂ R]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℂ R]
    {j : X → Y} {d : ℕ} {p : Y → Fin d → ℂ}

local notation "W" => (Fin d → ℂ)
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
local notation "Coeff" => (Fin n → Matrix (Fin d) (Fin d) ℂ)

/-- A global regular potential extending properly and continuously
to the whole affine cone is a potential for the original current.
The vanishing Ricci form on the regular part allows the soliton
comparison lemma to be applied to this potential. -/
theorem isCurrentHessian_of_regular (hw : IsPositiveForm w)
    (hj : IsEmbedding j) {F : Y → ℝ} (hF : IsProperMap F)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (f : FunR) (hf : ddC _ X f = w)
    (he : ∀ x, F (j x) = f x) (hR : hw.ricci = 0)
    (T : Coeff → Test →+ ℂ)
    (hT : ∀ y : Y, ∃ (U : Opens Y) (ψ : X → ℝ), y ∈ U ∧
      hw.HasLocalPotential j hj.continuous p hchart T U ψ) :
    hw.IsCurrentHessian j p hchart T F := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro B η
  have hc := isClosedEmbedding_of_affine p₀ hgen χ hsurj hcoord hp
  refine integral_eq_of_local_tests μ(w,hw) hc (T B)
    (currentTest w (p ∘ j) hchart (F ∘ j) B) ?_ η
  intro y
  obtain ⟨U,ψ,hy,hm,⟨C,hb⟩,hweak,hpot⟩ := hT y
  let A : Opens X := ⟨j ⁻¹' U,U.isOpen.preimage hj.continuous⟩
  have hs : hw.ricci + ddC _ X f = w := by rw [hR,hf,zero_add]
  obtain ⟨g,hg,_,heq,hd⟩ := hw.exists_regular_potential hs A ψ hb hweak
  have hae := hw.ae_eq_of_chart_representative A ψ g hm hg heq
  refine ⟨U,U.isOpen,hy,fun θ hθ ↦ ?_⟩
  let t : FunR := ⟨θ ∘ (p ∘ j),contMDiff_comp_projection _ _ θ.contDiff hchart⟩
  have hk := isCompact_tsupport_comp_affine p₀ hgen χ hsurj hcoord hp θ.hasCompactSupport
  obtain ⟨hi,_,he'⟩ := hw.integral_affine_of_representative hj hF hdim χ hsmooth p₀ hgen
    hcoord hp hchart f hf he U.isOpen ψ hm hb g hae hd θ (θ.contDiff.of_le (by simp))
    θ.hasCompactSupport t (fun _ ↦ rfl) hk hθ B
  rw [show F ∘ j = (f : X → ℝ) from funext he]
  exact ⟨hi,(hpot B θ hθ).trans he'.symm⟩

end LeanGeometry.Kahler.IsPositiveForm
