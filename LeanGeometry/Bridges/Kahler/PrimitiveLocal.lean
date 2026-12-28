module

public import LeanGeometry.Bridges.Kahler.PrimitiveRigidity
public import LeanGeometry.Bridges.Kahler.PrimitiveSection
public import LeanGeometry.Bridges.Kahler.PrimitiveChartVolume
public import LeanGeometry.Geometry.Kahler.PrimitiveOpenForm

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
  let W := restrictClosed w U
  have hW : IsPositiveForm W := positive_restrictClosed hw U
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let L := fun e z ↦ limUnder atTop (rescaledMetricMatrix w Φ a e z)
  let β := fun y : E ↦
    let z := (euclideanModelEquiv d).symm y
    let J := LinearMap.toMatrix' (fderiv ℂ R z).toLinearMap
    Jᴴ * L j (R z) * J
  obtain ⟨hβ₀,hβ,hpull⟩ := ae_limit_pullback_of_section w Φ ha hlim hd hm B j R b hR hbR
  have hloc (e : Chart n U) (k : Chart n X) (he : e.val = k.val.subtypeRestr hU) :
      ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
        let z := (euclideanModelEquiv n).symm y
        let D := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
        L k z = Dᴴ * β (q (u (e.val.symm z))) * D := by
    apply hpull k (potentialDomain e ⊤) (u ∘ e.val.symm)
    intro y hy z
    have hz : z ∈ e.val.target := hy.1
    refine ⟨?_,(hu e z hz).of_le (by simp),hrange _,?_⟩
    · rw [he] at hz
      exact k.val.subtypeRestr_target_subset hU hz
    · have hk : (e.val.symm z).val = k.val.symm z := by
        rw [he] at hz ⊢
        exact k.val.subtypeRestr_symm_apply hU hz
      rw [← hk]
      exact hbu _
  let t := fun s : ℝ ↦ max s 0
  let ε := fun s ↦ Real.exp (-2 * a * t s)
  let P := fun s ↦ primitiveOn U (p (t s))
  let A := fun s ↦ ε s • W + ddC n U (P s)
  have hpd (s : ℝ) := positive_restricted_primitive hw Φ a (t s) (p (t s)) hΦ
    (fun e z hz ↦ (hd (t s) e z hz).2) (fun e z hz v ↦ (hm e z hz v).1) U
  have hA : ∀ s, IsPositiveForm (A s) := fun s ↦ (hpd s).1
  have hdom (s : ℝ) : ∀ᵐ x ∂μ(U,W,hW), ∃ (e : Chart n U) (z : V(n)),
      z ∈ e.val.target ∧ e.val.symm z = x ∧
      let D := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix (A s) e z - Dᴴ * β (q (u x)) * D).PosSemidef := by
    apply (hW.ae_volume_iff_potentialDomain _).mpr
    intro e
    obtain ⟨x,he⟩ := Opens.chart_eq hU e.property
    let k := achart V(n) x.val
    filter_upwards [hloc e k he,ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hyD
    let z := (euclideanModelEquiv n).symm y
    have hz : z ∈ e.val.target := hyD.1
    have hk : z ∈ k.val.target := by
      rw [he] at hz
      exact k.val.subtypeRestr_target_subset hU hz
    refine ⟨e,z,hz,rfl,?_⟩
    have hm' := (tendsto_rescaledMetricMatrix w Φ a k hk (hm k z hk)).2.2.2.1 (t s)
    have heq : metricMatrix (A s) e z = rescaledMetricMatrix w Φ a k z (t s) :=
      metricMatrix_restricted_primitive w Φ a (t s) (p (t s))
        (fun e' z' hz' ↦ (hd (t s) e' z' hz').2) U e k he hz
    rw [heq]
    dsimp only [L] at hy
    rw [hy] at hm'
    exact hm'
  have ht : t =ᶠ[atTop] id := (eventually_ge_atTop 0).mono fun _ h ↦ max_eq_left h
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (mul_pos zero_lt_two ha) (tendsto_id.congr' ht.symm))
  have hP : TendstoLocallyUniformly (fun s x ↦ P s x) (b ∘ q ∘ u) atTop := by
    refine ((hlim.comp (Subtype.val : U → X) continuous_subtype_val).congr_right hbu).congr_inseparable ?_
    filter_upwards [ht] with s hs' x
    exact Inseparable.of_eq (by unfold P; rw [hs']; rfl)
  have hi : ε 0 = 1 := by simp [ε,t]
  have h₀ : A 0 = W := by
    have h₀' : P 0 = 0 := by
      change primitiveOn U (p (max 0 0)) = 0
      rw [max_self,hp₀]
      rfl
    unfold A
    rw [h₀',map_zero,hi,one_smul,add_zero]
  have hv (s : ℝ) (hs' : 0 ≤ s) : ENNReal.ofReal ((ε s ^ r)⁻¹) • μ(U,A s,hA s).map (q ∘ u) =
      (volume.restrict (B : Set E)).withDensity (fun y ↦ ENNReal.ofReal (f s y)) := by
    have h (v : ℝ) (hv' : v = s) : ∀ h' : IsPositiveForm
        (Real.exp (-2 * a * v) • W + ddC n U (primitiveOn U (p v))),
        ENNReal.ofReal ((Real.exp (-2 * a * v) ^ r)⁻¹) •
          μ(U,Real.exp (-2 * a * v) • W + ddC n U (primitiveOn U (p v)),h').map (q ∘ u) =
            (volume.restrict (B : Set E)).withDensity (fun y ↦ ENNReal.ofReal (f s y)) := by
      subst v
      exact hvol s hs'
    exact h (t s) (max_eq_left hs') (hA s)
  have hsaturate := (hW.exists_volume_saturation σ hdim S T hS hT u hu hs B hproper hrange
    hconn hfin b β hb hβ₀ hβ ε (fun _ ↦ Real.exp_pos _) hε P hA hP hdom
    (fun _ _ _ ↦ ⟨W,hW,fun s e z hz _ ↦ (hpd s).2 (le_max_right _ _) e z hz⟩)
    hi h₀ hdet f hf hlog hv).2
  intro x
  let e := achart V(n) x
  let k := achart V(n) x.val
  filter_upwards [(hW.ae_volume_iff_potentialDomain _).mp hsaturate e,hloc e k rfl,
    ae_restrict_mem (potentialDomain e ⊤).isOpen.measurableSet] with y hy hL hyD
  intro z
  have hz : z ∈ e.val.target := hyD.1
  obtain ⟨J,hJ,hM,hT'⟩ := hW.exists_frame_of_vertical_mul_det_eq_one σ T hT u hu e hz
    (hs e z hz) (β (q (u (e.val.symm z)))) (L k z) hL hy
  exact ⟨J,_,hJ,hM,hT'⟩

end LeanGeometry.Kahler
