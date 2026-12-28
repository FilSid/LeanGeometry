module

public import LeanGeometry.Bridges.Kahler.TorusRigidity
public import LeanGeometry.Geometry.Kahler.RadialCone
public import LeanGeometry.Bridges.Kahler.AmbientProduct
public import LeanGeometry.Bridges.Kahler.GradientMoments
public import LeanGeometry.Bridges.Kahler.RegularPotential

/-! # The radial metric and global non-pluripolar volume

Use the original affine and Cartier actions, the moment assumptions
and a bounded distributional potential near the vertex. The normalized
potential vanishes at the vertex and the same frame works for every
reference metric in the strict truncation product.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm
open KAWA Filter Set MeasureTheory Real Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff TensorProduct

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X] [T2Space Y]
    {w : ↥(closedForms n X)} {m l d : ℕ} {j : X → Y} {o : Y}
    {R M : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [Module.Invertible R M]
local notation "T" => (Fin l → ℂˣ)
local notation "Laurent" => AddMonoidAlgebra ℂ (Fin l → ℤ)
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩

/-- The radial and volume assertions hold for one pair of complex
flows and one normalized potential, including in dimension zero. -/
theorem normalized_rigidity_of_torus (hw : IsPositiveForm w) {f : FunR}
    (heq : hw.ricci + ddC n X f = w)
    (hMom : hw.HasFiniteGradientMoments f)
    (hj : IsEmbedding j) (hd : DenseRange j) {F : Y → ℝ} (hF : IsProperMap F)
    (hlow : ∃ a, ∀ y, a ≤ F y) (hf : ∀ x, F (j x) = f x)
    (hdim : ringKrullDim R = n)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (hlift : ∀ (e : Chart n X) x, x ∈ e.val.source →
      ∃ l : (Fin d → ℂ) → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val)
    (A : T →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] Laurent)
    (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → T) (b : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (b i * z))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ fun k ↦ χ (j x) (A (δ (t * Complex.I)) (p₀ k)))
        (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x) (Complex.I • hw.chartGradient f e (e.val x))) 0)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = χ o)
    (hpos : ∀ (ξ : T →* ℂ) (r : ℝ) (a : R), a ≠ 0 → ξ ≠ 1 →
      (∀ g, A g a = ξ g • a) → (∀ z, ξ (δ z) = Complex.exp (r * z)) → 0 < r)
    (hm : 0 < m)
    (B : T →* Module.End ℂ M) (τ : M →ₗ[ℂ] M ⊗[ℂ] Laurent)
    (hτ : ∀ g s, B g s = splitTorusEval M g (τ s))
    (hsemi : ∀ g (a : R) s, B g (a • s) = A g a • B g s)
    (hC : ∀ (Φ : Flow ℝ X) (Ψ : Flow ℝ Y), (∀ t x, j (Φ t x) = Ψ t (j x)) →
      (∀ y (t : ℝ) a, χ (Ψ t y) a = χ y (A (δ t) a)) →
      CartierTensor (n := n) m j Φ Ψ χ (fun t ↦ δ t) B)
    (U : Opens Y) (hU : o ∈ U) (ψ : X → ℝ)
    {K : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ K)
    (hψ : IsWeakPotential w ⟨j ⁻¹' U,U.isOpen.preimage hj.continuous⟩ ψ) :
    let G := fun y ↦ F y - F o
    let g : FunR := ContMDiffMap.const (-F o) + f
    ddC n X f = w ∧
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X)
      (hact : ∀ y t a, χ (P t y) a = χ y (A (δ t) a)) (he : ∀ t x, j (Q t x) = P t (j x)),
    let Φ := realTime Q
    let Ψ := realTime P
    let C := hC Φ Ψ (fun t x ↦ he t x) (fun y t a ↦ hact y t a)
    hw.IsRadialCone j o P Q G g ∧
    ∃ (s : M) (Ω : PositiveVolume n X) (b : ℝ),
      (∀ y, CartierFiber.eval M (χ y) s ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ (e : Chart n X) x, x ∈ e.val.source →
        log (Ω.density e (e.val x)) =
          log (Complex.normSq ((C.toCharts.coeff e (j x) s)⁻¹)) / (m : ℝ)) ∧
      (∀ x, hw.conePotential f Ω x = b + f x) ∧
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)
      let ν := hw.measureOfVolume Ω
      μ = ENNReal.ofReal (exp (-b)) • ν ∧
      μ.map j = ENNReal.ofReal (exp (-b)) • ν.map j ∧
      μ.map j (range j)ᶜ = 0 ∧ ν.map j (range j)ᶜ = 0 ∧
      IsFiniteMeasureOnCompacts (μ.map j) ∧ IsFiniteMeasureOnCompacts (ν.map j) ∧
      ∀ (a : ↥(closedForms n X)) (ha : IsPositiveForm a),
        ha.nonPluripolarTop j G = ENNReal.ofReal (exp (-b)) • ν.map j := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace Y := borel Y
  let : BorelSpace X := ⟨rfl⟩
  let : BorelSpace Y := ⟨rfl⟩
  intro G g
  obtain ⟨hμ,hG⟩ := hw.weightedVolume_of_finiteGradientMoments f hMom
  obtain ⟨u,hu,hub,_,hud⟩ := hw.exists_regular_potential heq
    ⟨j ⁻¹' U,U.isOpen.preimage hj.continuous⟩ ψ hb hψ
  obtain ⟨hR,hdd,P,Q,hact,he,hrot,hscale,hs,c,hc,hpos',hreal,hfg,hform,hen,hmetric,hlink⟩ :=
    hw.rigidity_of_torus heq hμ hG hj hd hF hlow hf hdim χ hsurj hsmooth p₀ hgen hcoord hp
      hchart hlift A ρ hρ δ b hδ hξ huniq hpos hm B τ hτ hsemi hC
      (U.isOpen.mem_nhds hU) u hu hub (fun e z hz hx ↦
        ⟨(hud e z hz hx).1.of_le (by simp),(hud e z hz hx).2⟩)
  have hc' : c = -F o := eq_neg_of_add_eq_zero_left hc
  have hhom := normalized_potential_complex_time (F := F) (o := o) P hc hreal hrot
  subst c
  have heqG : (fun y ↦ -F o + F y) = G := by
    funext y
    exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
  have hGg (x : X) : G (j x) = g x := by
    rw [← heqG]
    exact hfg x
  refine ⟨hdd,P,Q,hact,he,?_,?_⟩
  · obtain ⟨hcont,hprop,hlb,hupp,hun⟩ := normalized_potential_extension hF hd o
    refine ⟨hR,hform,he,?_,hcont,hprop,hlb,hupp,hun,sub_self _,?_,hhom,hGg,hen,
      hscale,hmetric,hlink⟩
    · obtain ⟨P',Q',hact',he',_,_,hvel,_⟩ :=
        hw.exists_torus_flow hj χ hsurj hsmooth p₀ hgen hcoord hp hchart hlift A ρ hρ δ b hδ hξ
      have hi : Q = Q' := by
        apply Flow.ext
        intro t x
        apply hj.injective
        apply hp.injective
        funext k
        rw [he,he',hcoord,hcoord,hact,hact']
      rw [hi]
      intro x t e hx
      have hz := e.val.map_source hx
      have hg : g ∘ e.val.symm = fun y ↦ -F o + (f ∘ e.val.symm) y := rfl
      have he' : (globalDC n X g).val e (e.val (realTime Q' t x)) =
          (globalDC n X f).val e (e.val (realTime Q' t x)) := by
        refine ContinuousAlternatingMap.ext fun v ↦ ?_
        rw [globalDC_apply g e hz, globalDC_apply f e hz, hg, fderiv_const_add]
      rw [chartGradient,he']
      exact hvel x t e hx
    intro y
    rw [← heqG]
    exact hpos' y
  obtain ⟨s,Ω,b',hn,hflat,hlog,hpot,hvol,hpush,hz,hz',hi,hi'⟩ := hs
  refine ⟨s,Ω,b',hn,hflat,hlog,hpot,hvol,hpush,hz,hz',hi,hi',fun a ha ↦ ?_⟩
  rw [ha.nonPluripolarTop_eq hw hGg hform]
  exact hpush

end LeanGeometry.Kahler.IsPositiveForm
