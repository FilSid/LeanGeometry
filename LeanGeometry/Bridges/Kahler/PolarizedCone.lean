module

public import LeanGeometry.Bridges.Kahler.AmbientRigidity
public import LeanGeometry.Bridges.Kahler.ConeVolume
public import LeanGeometry.Geometry.Kahler.CanonicalCoefficients
public import LeanGeometry.Geometry.Kahler.CanonicalPotential
import LeanGeometry.Geometry.Kahler.ConeMetric
import LeanGeometry.Geometry.Kahler.ConeVertex
import LeanGeometry.Geometry.Kahler.OrbitBounds
import LeanGeometry.Geometry.Kahler.ConeDrift

/-! # The same volume, radial potential and metric in the equivariant setting

Derive the metric conclusions on the regular locus from the finite
anticanonical action. Only a bound at the attracting vertex is used.
The volume equality refers to the original regular metric and the
density of the selected frame. Identifying the singular current and
its Monge–Ampère measure requires a separate argument.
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

/-- Joint equivariant reduction of the metric, measure and ambient radius
in §4. The only bound concerns regular points near the vertex. -/
theorem rigidity_of_anticanonical (hw : IsPositiveForm w) {f : FunR}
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
    {ι : Type*} [Fintype ι] (h : Y → ι → ℂ) (α : ι → ℝ) (hc : Continuous h)
    (hr : ∀ y, h y ≠ 0 ↔ y ∈ range j)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((h ∘ j) ∘ e.val.symm) z)
    (hs : ∀ x t k, h (j (Φ t x)) k = (exp (α k * t) : ℂ) * h (j x) k)
    {d : ℕ} {q : Y → Fin d → ℂ} (hq : IsEmbedding q) (ho : q o = 0)
    {β : Fin d → ℝ} (hβ : ∀ k, 0 < β k)
    (hscale : ∀ y t k, q (Ψ t y) k = (exp (β k * t) : ℂ) * q y k)
    (A : AnticanonicalFamily (n := n) m j Φ Ψ o E r) (hm : 0 < m)
    (hbound : ∀ i, A.σ i o ≠ 0 → ∃ D : ℝ, ∀ᶠ p in 𝓝 o, ∀ x, j x = p →
      let e := achart V x
      |f x - log (metricMatrix w e (e.val x)).det.re +
        log (Complex.normSq ((A.T e (j x) (A.σ i (j x)))⁻¹)) / (m : ℝ)| ≤ D) :
    hw.ricci = 0 ∧ ddC n X f = w ∧
    (∃ (i : I) (Ω : PositiveVolume n X) (b : ℝ), (∀ y, A.σ i y ≠ 0) ∧ ricciVolume Ω = 0 ∧
      (∀ (e : Chart n X) x, x ∈ e.val.source →
        log (Ω.density e (e.val x)) =
          log (Complex.normSq ((A.T e (j x) (A.σ i (j x)))⁻¹)) / (m : ℝ)) ∧
      (∀ x, hw.conePotential f Ω x = b + f x) ∧
      riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw) =
        ENNReal.ofReal (exp (-b)) • hw.measureOfVolume Ω) ∧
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
  obtain ⟨i,s,hne,hval,hhol,hn,hov,hact⟩ :=
    A.exists_coefficients hq.isInducing ho hβ hscale hequiv
  obtain ⟨Ω,hflat,hlog,hp,hrot⟩ :=
    hw.exists_volume_of_anticanonical heq ha Φ hflow hreg hm (r i) s hhol hn hov hact
  have hvol (e : Chart n X) (x : X) (hx : x ∈ e.val.source) :
      log (Ω.density e (e.val x)) =
        log (Complex.normSq ((A.T e (j x) (A.σ i (j x)))⁻¹)) / (m : ℝ) := by
    rw [hlog e _ (e.val.map_source hx),hval,e.val.left_inv hx]
  obtain ⟨a,_,hpair,_⟩ := hw.exists_const_driftLaplacian heq hp ha hrot
  let H (y : Y) := 2 * (a + F y)
  have hH : Continuous H := continuous_const.mul (continuous_const.add hF.continuous)
  have horbit (x : X) (t : ℝ) :
      HasDerivAt (fun u ↦ hw.conePotential f Ω (Φ u x)) (H (j (Φ t x))) t := by
    unfold H
    rw [hf, ← hpair]
    exact hw.hasDerivAt_gradient_flow Φ hflow _ _
      (fun e _ hz ↦ (hw.gradientPair_apply _ _ e hz).symm) x t
  have hb : ∃ D : ℝ, ∀ᶠ p in 𝓝 o, ∀ x, j x = p → |hw.conePotential f Ω x| ≤ D := by
    obtain ⟨D,hD⟩ := hbound i (hne o)
    refine ⟨D,hD.mono ?_⟩
    intro p hp x hx
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    have heq' := hw.conePotential_apply f Ω e (e.val.map_source he)
    rw [e.val.left_inv he,hvol e x he] at heq'
    rw [heq']
    exact hp x hx
  have hl := Ψ.locally_bounded_of_vertex Φ hequiv hq.isInducing ho hβ hscale hH horbit hb
  obtain ⟨_,⟨b,hb⟩,hR,hdd,c,hg,hgrad,_,_,hen,hhom,hhomeo⟩ :=
    hw.rigidity_of_homogeneous heq hp ha hrot hμ hG hj hF hlow hf Φ hflow h α hc hr hh hs
      hq ho hβ (by intro x t k; rw [hequiv,hscale]) hl
  obtain ⟨hz,hpos,hscale'⟩ := Ψ.extend_homogeneous_potential Φ hd hequiv hq ho hβ hscale
    hF hlow c (by intro x t; rw [hf,hf]; exact hhom x t)
  refine ⟨hR,hdd,⟨i,Ω,b,hne,hflat,hvol,hb,hw.volume_eq_smul_of_ae_conePotential_eq f Ω
    (Eventually.of_forall hb)⟩,c,hz,hpos,hscale',fun x ↦ congrArg (c + ·) (hf x),
    hg,hen,?_,hhomeo⟩
  intro e a z hz hu s hs hx b d u v hv hw'
  obtain ⟨hd,ht⟩ := hreg (log s) e a z hz hx
  refine hw.radial_metric Φ hg hen ?_ e a hz hu hs hx hd
    (ht.differentiableAt two_ne_zero) b d u v hv hw'
  intro x t e he
  rw [hgrad e _ (e.val.map_source he)]
  exact hflow x t e he

end LeanGeometry.Kahler.IsPositiveForm
