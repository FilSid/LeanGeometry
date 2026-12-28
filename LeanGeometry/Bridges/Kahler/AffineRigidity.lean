module

public import LeanGeometry.Bridges.Kahler.PolarizedCone
public import LeanGeometry.Bridges.Kahler.SingularProjection
public import LeanGeometry.Geometry.Kahler.ReebEmbedding
import LeanGeometry.Geometry.Kahler.VertexWeight
import LeanGeometry.Geometry.Kahler.ConeAffineFamily
import LeanGeometry.Geometry.Kahler.AmbientVolume

/-! # Regular rigidity for an affine cone presented by arbitrary generators

No homogeneous generators, equations of the singular set or projection of
that set are chosen in the hypotheses. The vertex weight bound follows
from a bounded local potential in the regular charts. The measures on
the ambient space are the pushforwards from the regular locus. The
Bedford–Taylor characterization is a separate question.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Set MeasureTheory Real Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] [T2Space Y]
    {w : ↥(closedForms n X)} {m : ℕ} {j : X → Y} {Φ : Flow ℝ X} {Ψ : Flow ℝ Y} {o : Y}
    {E : Y → Type*} [∀ y, AddCommMonoid (E y)] [∀ y, Module ℂ (E y)]
    {I : Type*} [Fintype I] {r : I → ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

variable {R T : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] [CommMonoid T]

/-- Use the smooth complex points of a normal affine domain and an
ordinary affine presentation. The positive real weights, singular
cutoffs and bounds for the canonical weight are derived. -/
theorem rigidity_of_affine_action (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC n X f = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hμ : IsFiniteMeasure (hw.weightedVolume f))
    (hG : Integrable (hw.gradientSq f) (hw.weightedVolume f))
    (hj : IsEmbedding j) (hd : DenseRange j) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (j x) = f x)
    (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x))
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (Φ u x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hreg : ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ g.val.source →
      let B := fun u ↦ g.val ∘ Φ u ∘ e.val.symm
      ContDiffAt ℂ 2 (B t) z ∧ ContDiffAt ℝ 2 (Function.uncurry B) (t,z))
    (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (hdim : ringKrullDim R = n)
    {d : ℕ} (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    {ρ : T →* (R →ₐ[ℂ] R)} {δ : ℝ → T} (hweight : HasReebDecomposition ρ δ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (ρ g a) = ξ a) → ξ = χ o)
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (ρ (δ t) a))
    (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r) (hm : 0 < m)
    {U : Set Y} (hU : U ∈ 𝓝 o) (ψ : X → ℝ) (hψ : ContinuousOn ψ (j ⁻¹' U))
    {B : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ B)
    (hdψ : ∀ (e : Chart n X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ 2 (ψ ∘ e.val.symm) z ∧ localDDC (ψ ∘ e.val.symm) z = w.val e z) :
    hw.ricci = 0 ∧ ddC n X f = w ∧
    (∃ (i : I) (Ω : PositiveVolume n X) (b : ℝ), (∀ y, A.σ i y ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ (e : Chart n X) x, x ∈ e.val.source →
        log (Ω.density e (e.val x)) =
          log (Complex.normSq ((A.T e (j x) (A.σ i (j x)))⁻¹)) / (m : ℝ)) ∧
      (∀ x, hw.conePotential f Ω x = b + f x) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)
      let ν := hw.measureOfVolume Ω
      μ = ENNReal.ofReal (exp (-b)) • ν ∧
      μ.map j = ENNReal.ofReal (exp (-b)) • ν.map j ∧
      μ.map j (range j)ᶜ = 0 ∧ ν.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (μ.map j) ∧ IsFiniteMeasureOnCompacts (ν.map j)) ∧
    ∃ c : ℝ,
      let G := fun y ↦ c + F y
      let g : FunR := ContMDiffMap.const c + f
      G o = 0 ∧ (∀ y, 0 < G y ↔ y ≠ o) ∧ (∀ y t, G (Ψ t y) = exp (2 * t) * G y) ∧
      (∀ x, G (j x) = g x) ∧ ddC n X g = w ∧ (∀ x, hw.gradientSq g x = 2 * g x) ∧
      (∀ (e a : Chart n X) z, z ∈ e.val.target → 2 * g (e.val.symm z) = 1 →
        ∀ s : ℝ, 0 < s → Φ (log s) (e.val.symm z) ∈ a.val.source →
        ∀ (b d : ℝ) (u v : V), fderiv ℝ (g ∘ e.val.symm) z u = 0 →
        fderiv ℝ (g ∘ e.val.symm) z v = 0 →
        let B := fun p : ℝ × V ↦ a.val (Φ (log p.1) (e.val.symm p.2))
        let L := fderiv ℝ B (s,z)
        w.val a (B (s,z)) ![L (b,u), Complex.I • L (d,v)] =
          b * d + s ^ 2 * w.val e z ![u, Complex.I • v]) ∧
      let P := {x : X // 0 < g x}
      ∃ e : (Ioi (0 : ℝ) × {x : P // √(2 * g x.val) = 1}) ≃ₜ P,
        (∀ s p, (e (s,p)).val = Φ (log s.val) p.val.val) ∧
        (∀ x, (e.symm x).1.val = √(2 * g x.val)) ∧
        (∀ x, (e.symm x).2.val.val = Φ (-log (√(2 * g x.val))) x.val) := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  have hχ : Function.Injective χ := by
    intro y z hyz
    exact hp.injective (funext fun k ↦ by rw [hcoord,hcoord,hyz])
  obtain ⟨d',q₀,β,hgen',hq,ho,hβ,hscale,hchart'⟩ :=
    hweight.exists_positive_embedding Ψ χ o huniq hact p₀ hgen hcoord hp j hchart
  obtain ⟨N,h,α,hc,hr,hh,hs⟩ :=
    Ψ.exists_homogeneous_family_of_smoothLocus Φ j hequiv hscale hq.continuous hchart'
      q₀ hgen' χ (fun _ _ ↦ rfl) hsmooth
  have hproj : o ∉ range j → ∃ (s : ℕ) (u : Y → Fin s → ℂ), Continuous u ∧ s + 1 < n ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ 2 ((u ∘ j) ∘ e.val.symm) z) ∧
      {y | y ∉ range j ∧ u y = u o}.Finite := by
    intro hsing
    obtain ⟨s,hn,u,hfin⟩ := exists_finite_singular_projection_on χ hχ j hsmooth hdim hsing
    have he (i : Fin s) := regular_evaluation p₀ hgen χ hcoord j hp.continuous hchart (u i)
    exact ⟨s,fun y i ↦ χ y (u i),continuous_pi fun i ↦ (he i).1,hn,
      fun e z hz ↦ contDiffAt_pi.mpr fun i ↦ ((he i).2 e z hz).of_le (by simp),hfin⟩
  let : WeaklyLocallyCompactSpace Y := ⟨fun y ↦ by
    obtain ⟨K,hK,hKy⟩ := exists_compact_mem_nhds (F y)
    exact ⟨F ⁻¹' K,hF.isCompact_preimage hK,hF.continuous.continuousAt hKy⟩⟩
  have hbound := hw.anticanonical_weight_bounded heq hj h hc hr
    (fun e z hz ↦ (hh e z hz).of_le (by simp)) hproj hU ψ hψ hb hdψ hq.isInducing ho hβ hscale A hm
  obtain ⟨hR,hdd,⟨i,Ω,b,hne,hflat,hlog,hpot,hvol⟩,hcone⟩ :=
    hw.rigidity_of_anticanonical heq ha hμ hG hj hd hF hlow hf hequiv hflow hreg
      h α hc hr hh hs hq ho hβ hscale A hm hbound
  have hro : IsOpen (range j) := by
    rw [show range j = h ⁻¹' ({0} : Set (Fin N → ℂ))ᶜ from Set.ext fun y ↦ (hr y).symm]
    exact isClosed_singleton.isOpen_compl.preimage hc
  exact ⟨hR,hdd,⟨i,Ω,b,hne,hflat,hlog,hpot,hvol,
    finite_ambient_volumes hj.continuous.measurable hro.measurableSet hF.continuous
      hf hμ hvol⟩,hcone⟩

end LeanGeometry.Kahler.IsPositiveForm
