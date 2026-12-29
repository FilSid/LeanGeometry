module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureSection

/-! # Horizontal determinant equality on one regular inverse image

Work on the inverse image of a connected regular base ball. One local
section fixes a weak Hessian representative for the descended potential.
The weak pullback identity holds on every chart and supplies the lower
bound required in the collapsing volume estimate. Log-concavity then
gives determinant saturation, expressed in the original ambient metric.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR(" Z ")" => C^∞⟮𝓘(ℝ, V(n)), Z; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

/-- The projected density criterion for the determinant identity on an
open inverse image. The restricted region need not be flow invariant. -/
theorem ae_frame_of_section (hw : IsPositiveForm w) (Φ : Flow ℝ X) {a : ℝ} (ha : 0 < a)
    (hΦ : ∀ (s : ℝ) (e f : Chart n X) z, z ∈ e.val.target → Φ s (e.val.symm z) ∈ f.val.source →
      DifferentiableAt ℂ (f.val ∘ Φ s ∘ e.val.symm) z)
    (p : ℝ → FunR(X)) (g : X → ℝ) (hp₀ : p 0 = 0)
    (hlim : TendstoLocallyUniformly (fun t x ↦ p t x) g atTop)
    (hd : ∀ (t : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (p t ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
          Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p t ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hdim : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (U : Opens X) [hU : Nonempty U] [SigmaCompactSpace U] (u : U → V(d))
    (hu : ∀ (e : Chart n U) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n U) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (B : Opens E) (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (hrange : ∀ x, q (u x) ∈ B) (hconn : IsConnected (B : Set E))
    (hfin : volume (B : Set E) < ⊤)
    (b : E → ℝ) (hb : ContinuousOn b B) (hbu : ∀ x : U, g x.val = b (q (u x)))
    (j : Chart n X) (R : V(d) → V(n))
    (hR : ∀ y ∈ B, R ((euclideanModelEquiv d).symm y) ∈ j.val.target ∧
      ContDiffAt ℂ 2 R ((euclideanModelEquiv d).symm y))
    (hbR : ∀ y ∈ B, g (j.val.symm (R ((euclideanModelEquiv d).symm y))) = b y)
    (hdet : ∀ᵐ y ∂volume.restrict (B : Set E),
      let z := (euclideanModelEquiv d).symm y
      let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
      let L := limUnder atTop (rescaledMetricMatrix w Φ a j (R z))
      0 < (Jᴴ * L * J).det.re)
    (f : ℝ → E → ℝ) (hf : ∀ s ≥ 0, AEMeasurable (f s) (volume.restrict (B : Set E)))
    (hlog : ∀ᵐ y ∂volume.restrict (B : Set E), ConcaveOn ℝ (Ici 0) (fun s ↦ Real.log (f s y)))
    (hvol : letI : MeasurableSpace U := borel U
            ∀ t ≥ 0, let ε := Real.exp (-2 * a * t)
              let A := ε • restrictClosed w U + ddC n U (primitiveOn U (p t))
              ∀ hA : IsPositiveForm A, ENNReal.ofReal ((ε ^ r)⁻¹) • μ(U,A,hA).map (q ∘ u) =
                (volume.restrict (B : Set E)).withDensity (fun y ↦ ENNReal.ofReal (f t y))) :
    ∀ x : U, ∀ᵐ y ∂volume.restrict (potentialDomain (achart V(n) x) ⊤),
      let z := (euclideanModelEquiv n).symm y
      ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
        Function.Injective J.mulVec ∧
        let L := limUnder atTop (rescaledMetricMatrix w Φ a (achart V(n) x.val) z)
        let W := metricMatrix (restrictClosed w U) (achart V(n) x) z
        let M := (Jᴴ * W * J).submatrix σ.symm σ.symm
        (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
        M.det.re = M.toBlocks₂₂.det.re * β.det.re := by
  have hslot : S.card + 1 = d := by rw [hS, Nat.sub_add_cancel hdim]
  exact (measure_eq_and_ae_frame_of_section hw Φ ha hΦ p g hp₀ hlim hd hm σ S T
    (Or.inr hslot) hT U u hu hs B hproper hrange hconn hfin b hb hbu j R hR hbR hdet f hf hlog hvol).2.2.2

end LeanGeometry.Kahler
