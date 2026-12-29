module

public import LeanGeometry.Geometry.Kahler.DiracLocalAdjointPair

/-! # Formal adjoints and the integrated Kodaira–Bochner formula on a chart

Only the left input is required to have compact support inside the chart.
The measure can be any additive Haar measure in the holomorphic coordinates.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter MeasureTheory LeanGeometry.Exterior
open scoped ContDiff Matrix.Norms.Elementwise ComplexConjugate Topology Manifold

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u v : (Fin n → ℂ) → (Finset (Fin n) → ℂ)}
    {L : (Fin n → ℂ) → ℝ}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {w : ↥(closedForms n X)}
variable (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure]

private theorem dolbeault_adjoint (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : (HasCompactSupport u ∧ tsupport u ⊆ e.val.target) ∨
      (HasCompactSupport v ∧ tsupport v ⊆ e.val.target)) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyDolbeault G u) v z ∂μ) =
      ∫ z, polyPair G L u (polyCodifferential L v) z ∂μ := by
  intro G
  obtain ⟨K, hk, hs, h₀⟩ : ∃ K : Set V, IsCompact K ∧ K ⊆ e.val.target ∧
      (K = tsupport u ∨ K = tsupport v) := by
    rcases hc with h | h
    · exact ⟨_, h.1.isCompact, h.2, Or.inl rfl⟩
    · exact ⟨_, h.1.isCompact, h.2, Or.inr rfl⟩
  let Y (i : Fin n) (z : V) := lift (G z) *ᵥ (annihilate i *ᵥ v z)
  have hy (i : Fin n) (z : V) (hz : z ∈ K) : ContDiffAt ℝ ∞ (Y i) z := by
    refine smooth_lift_mulVec (metricMatrix_smooth w e (hs hz)) ?_
    let A := (annihilate i).mulVecLin.toContinuousLinearMap.restrictScalars ℝ
    exact A.contDiff.contDiffAt.comp z (hv z (hs hz))
  refine integral_weighted_pair_eq μ hk (fun z hz ↦ hL z (hs hz))
    (fun z hz ↦ hu z (hs hz)) hy ?_ ?_ ?_ ?_ ?_ ?_
  · intro i z hz
    rcases h₀ with rfl | rfl
    · rw [image_eq_zero_of_notMem_tsupport hz, star_zero, zero_dotProduct]
    · simp only [Y, image_eq_zero_of_notMem_tsupport hz, mulVec_zero, dotProduct_zero]
  · intro z hz
    exact polyPair_smooth (metricMatrix_smooth w e (hs hz)) (hL _ (hs hz))
      (hw.polyDolbeault_smooth e (hs hz) (hu _ (hs hz))) (hv _ (hs hz))
  · intro z hz
    exact polyPair_smooth (metricMatrix_smooth w e (hs hz)) (hL _ (hs hz)) (hu _ (hs hz))
      (polyCodifferential_smooth (hL _ (hs hz)) (hv _ (hs hz)))
  · intro z hz
    rcases h₀ with rfl | rfl
    · rw [polyPair, polyDolbeault_eq_zero_of_notMem_tsupport G hz, star_zero,
        zero_dotProduct, mul_zero]
    · rw [polyPair, image_eq_zero_of_notMem_tsupport hz, mulVec_zero, dotProduct_zero, mul_zero]
  · intro z hz
    rcases h₀ with rfl | rfl
    · rw [polyPair, image_eq_zero_of_notMem_tsupport hz, star_zero, zero_dotProduct, mul_zero]
    · rw [polyPair, polyCodifferential_eq_zero_of_notMem_tsupport L hz,
        mulVec_zero, dotProduct_zero, mul_zero]
  · intro z hz
    rw [polyPair, polyPair, hw.polyDolbeault_pair e (hs hz),
      hw.lift_polyCodifferential e (hs hz) L ((hv z (hs hz)).differentiableAt (by simp)),
      dotProduct_neg, dotProduct_sum, mul_neg, sub_neg_eq_add, Finset.sum_add_distrib, mul_add]

/-- Formal adjoint of the raised Dolbeault differential on the chart. -/
theorem IsPositiveForm.integral_polyDolbeault (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyDolbeault G u) v z ∂μ) =
      ∫ z, polyPair G L u (polyCodifferential L v) z ∂μ :=
  dolbeault_adjoint μ hw e hL hu hv (Or.inl ⟨hc, hs⟩)

/-- The smooth codifferential with compactly supported input is adjoint to the
Dolbeault differential with arbitrary smooth input on the chart. -/
theorem IsPositiveForm.integral_polyCodifferential (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyCodifferential L u) v z ∂μ) =
      ∫ z, polyPair G L u (polyDolbeault G v) z ∂μ := by
  intro G
  have h := congrArg (starRingEnd ℂ) (dolbeault_adjoint μ hw e hL hv hu (Or.inr ⟨hc, hs⟩))
  rw [← integral_conj, ← integral_conj] at h
  refine Eq.trans (integral_congr_ae (ae_of_all μ fun z ↦ ?_))
    (h.symm.trans (integral_congr_ae (ae_of_all μ fun z ↦ ?_)))
  · by_cases hz : z ∈ tsupport u
    · exact (polyPair_star (metricMatrix_isHermitian w e (hs hz)) L v
        (polyCodifferential L u)).symm
    simp only [polyPair, polyCodifferential_eq_zero_of_notMem_tsupport L hz, star_zero,
      mulVec_zero, dotProduct_zero, zero_dotProduct, mul_zero, map_zero]
  · by_cases hz : z ∈ tsupport u
    · exact polyPair_star (metricMatrix_isHermitian w e (hs hz)) L (polyDolbeault G v) u
    simp only [polyPair, image_eq_zero_of_notMem_tsupport hz, star_zero, mulVec_zero,
      dotProduct_zero, zero_dotProduct, mul_zero, map_zero]

/-- Formal self-adjointness of the weighted Dirac operator in polyvector coordinates. -/
theorem IsPositiveForm.integral_polyDirac (hw : IsPositiveForm w)
    (e : Chart n X) (hL : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ L z)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    (∫ z, polyPair G L (polyDirac G L u) v z ∂μ) =
      ∫ z, polyPair G L u (polyDirac G L v) z ∂μ := by
  intro G
  have hi {p q : V → W} (hp : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ p z)
      (hq : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ q z) (h0 : ∀ z ∉ tsupport u, p z = 0) :
      Integrable (polyPair G L p q) μ :=
    integrable_of_smooth_on_compact μ hc.isCompact
      (fun z hz ↦ polyPair_smooth (metricMatrix_smooth w e (hs hz)) (hL z (hs hz))
        (hp z (hs hz)) (hq z (hs hz)))
      (fun z hz ↦ by rw [polyPair, h0 z hz, star_zero, zero_dotProduct, mul_zero])
  have hd {p : V → W} (hp : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ p z) :
      ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ (polyDolbeault G p) z :=
    fun z hz ↦ hw.polyDolbeault_smooth e hz (hp z hz)
  have hδ {p : V → W} (hp : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ p z) :
      ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ (polyCodifferential L p) z :=
    fun z hz ↦ polyCodifferential_smooth (hL z hz) (hp z hz)
  have h₁ (z : V) : polyPair G L (polyDirac G L u) v z =
      polyPair G L (polyDolbeault G u) v z + polyPair G L (polyCodifferential L u) v z := by
    simp only [polyPair, polyDirac, star_add, add_dotProduct, mul_add]
  have h₂ (z : V) : polyPair G L u (polyDirac G L v) z =
      polyPair G L u (polyDolbeault G v) z + polyPair G L u (polyCodifferential L v) z := by
    simp only [polyPair, polyDirac, mulVec_add, dotProduct_add, mul_add]
  simp_rw [h₁, h₂]
  rw [integral_add (hi (hd hu) hv fun _ hz ↦ polyDolbeault_eq_zero_of_notMem_tsupport G hz)
      (hi (hδ hu) hv fun _ hz ↦ polyCodifferential_eq_zero_of_notMem_tsupport L hz),
    integral_add (hi hu (hd hv) fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
      (hi hu (hδ hv) fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz),
    hw.integral_polyDolbeault μ e hL hu hv hc hs,
    hw.integral_polyCodifferential μ e hL hu hv hc hs, add_comm]


variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- Integrated local Kodaira–Bochner formula with an independent test field. -/
theorem IsPositiveForm.integral_polyDirac_sq_of_ricci_add_ddC_eq (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L u (polyDirac G L (polyDirac G L v)) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ := by
  intro G L
  let T := Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ))
  let q (y : V) := T *ᵥ v y
  let Y (i : Fin n) (y : V) := lift (G y) *ᵥ raisedBar G i v y
  have hL (z : V) (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ L z :=
    hw.chartLogWeight_smooth f e hz
  have hq (z : V) (hz : z ∈ tsupport u) : ContDiffAt ℝ ∞ (polyPair G L u q) z :=
    polyPair_smooth (metricMatrix_smooth w e (hs hz)) (hL z (hs hz)) (hu z (hs hz))
      ((T.mulVecLin.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp z
        (hv z (hs hz)))
  have hb (z : V) (hz : z ∈ tsupport u) : ContDiffAt ℝ ∞ (polyBarPair G L u v) z :=
    hw.polyBarPair_smooth e (hs hz) (hL z (hs hz)) (hu z (hs hz)) (hv z (hs hz))
  have hq0 (z : V) (hz : z ∉ tsupport u) : polyPair G L u q z = 0 := by
    rw [polyPair, image_eq_zero_of_notMem_tsupport hz, star_zero, zero_dotProduct, mul_zero]
  have hb0 (z : V) (hz : z ∉ tsupport u) : polyBarPair G L u v z = 0 := by
    simp only [polyBarPair, wirtingerBar, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply,
      smul_zero, add_zero, star_zero, zero_dotProduct, Finset.sum_const_zero, mul_zero]
  have hy (i : Fin n) (z : V) (hz : z ∈ tsupport u) : ContDiffAt ℝ ∞ (Y i) z :=
    smooth_lift_mulVec (metricMatrix_smooth w e (hs hz))
      (hw.raisedBar_smooth e (hs hz) (hv z (hs hz)) i)
  have hd (z : V) (hz : z ∈ e.val.target) :
      ContDiffAt ℝ ∞ (polyDirac G L (polyDirac G L v)) z :=
    hw.polyDirac_smooth e hz (hL z hz)
      (hw.polyDirac_smooth e hz (hL z hz) (hv z hz))
  have hi : Integrable (fun z ↦ (a : ℂ) * polyPair G L u q z) μ :=
    (integrable_of_smooth_on_compact μ hc.isCompact hq hq0).const_mul _
  rw [← integral_const_mul, ← integral_add
    (integrable_of_smooth_on_compact μ hc.isCompact hb hb0) hi]
  symm
  refine integral_weighted_pair_eq μ hc.isCompact (fun z hz ↦ hL z (hs hz))
    (fun z hz ↦ hu z (hs hz)) hy ?_ ?_ ?_ ?_ ?_ ?_
  · intro i z hz
    rw [image_eq_zero_of_notMem_tsupport hz, star_zero, zero_dotProduct]
  · exact fun z hz ↦ (hb z hz).add (contDiffAt_const.mul (hq z hz))
  · exact fun z hz ↦ polyPair_smooth (metricMatrix_smooth w e (hs hz)) (hL z (hs hz))
      (hu z (hs hz)) (hd z (hs hz))
  · intro z hz
    rw [hb0 z hz, hq0 z hz, mul_zero, add_zero]
  · intro z hz
    rw [polyPair, image_eq_zero_of_notMem_tsupport hz, star_zero, zero_dotProduct, mul_zero]
  · intro z hz
    have h := hw.polyDirac_sq_of_ricci_add_ddC_eq hRic e (hs hz)
      ((hv z (hs hz)).of_le (by simp))
    change lift (G z) *ᵥ polyDirac G L (polyDirac G L v) z =
      -(∑ i, weightedPartial L i (Y i) z) + (a : ℂ) • (lift (G z) *ᵥ q z) at h
    change polyBarPair G L u v z + (a : ℂ) * polyPair G L u q z -
      polyPair G L u (polyDirac G L (polyDirac G L v)) z = _
    rw [polyPair, polyPair, h, dotProduct_add, dotProduct_neg, dotProduct_sum,
      dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib, polyBarPair]
    unfold Y
    ring

/-- The Kähler–Ricci shrinker specialization of
`IsPositiveForm.integral_polyDirac_sq_of_ricci_add_ddC_eq`. -/
theorem IsKahlerRicciShrinker.integral_polyDirac_sq [T3Space X]
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ}
    (hr : IsKahlerRicciShrinker w f a)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L u (polyDirac G L (polyDirac G L v)) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ :=
  IsPositiveForm.integral_polyDirac_sq_of_ricci_add_ddC_eq μ hr.positive hr.equation e hu hv hc hs

/-- The weighted energy pairing of two Dirac derivatives equals the full
antiholomorphic derivative pairing plus the scale times the degree pairing. -/
theorem IsPositiveForm.integral_polyDirac_pair_of_ricci_add_ddC_eq (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L (polyDirac G L u) (polyDirac G L v) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ := by
  intro G L
  have hL (z : V) (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ L z :=
    hw.chartLogWeight_smooth f e hz
  exact (hw.integral_polyDirac μ e hL hu
      (fun z hz ↦ hw.polyDirac_smooth e hz (hL z hz) (hv z hz)) hc hs).trans
    (hw.integral_polyDirac_sq_of_ricci_add_ddC_eq μ hRic e hu hv hc hs)

/-- The Kähler–Ricci shrinker specialization of
`IsPositiveForm.integral_polyDirac_pair_of_ricci_add_ddC_eq`. -/
theorem IsKahlerRicciShrinker.integral_polyDirac_pair [T3Space X]
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ}
    (hr : IsKahlerRicciShrinker w f a)
    (e : Chart n X)
    (hu : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ u z)
    (hv : ∀ z ∈ e.val.target, ContDiffAt ℝ ∞ v z)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ e.val.target) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    (∫ z, polyPair G L (polyDirac G L u) (polyDirac G L v) z ∂μ) =
      (∫ z, polyBarPair G L u v z ∂μ) +
      (a : ℂ) * ∫ z, polyPair G L u
        (fun y ↦ Matrix.diagonal (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ v y) z ∂μ :=
  IsPositiveForm.integral_polyDirac_pair_of_ricci_add_ddC_eq μ hr.positive hr.equation e hu hv hc hs

end LeanGeometry.Kahler
