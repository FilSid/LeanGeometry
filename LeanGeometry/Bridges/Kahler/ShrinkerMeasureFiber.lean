module

public import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFrame
public import LeanGeometry.Bridges.Kahler.ConeVolume
public import LeanGeometry.Geometry.Kahler.PrimitiveVertical
import LeanGeometry.Geometry.Kahler.DiracLogChange

/-! # Actual fiber volume and the full horizontal mixed coefficient -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function IsManifold Matrix MeasureTheory
open scoped ContDiff Manifold Topology ComplexOrder ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "M(" m ")" => Matrix (Fin m) (Fin m) ℂ
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(d)} {y : V(d)}
  {P : V(n) ≃L[ℂ] (V(d) × V(r))} {w : ↥(closedForms n X)}
  [ChartedSpace V(r) {p // q p = y}]
  {b : ↥(closedForms r {p // q p = y})}

/-- For a positive form restricted to a fiber, the top horizontal mixed
coefficient times the induced relative canonical density recovers the
fiber metric density, including the Jacobian of the ordered splitting. -/
theorem IsPositiveForm.fiber_vertical_density (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    (A : Chart r {p // q p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (hb : IsPositiveForm b) (e : Chart r {p // q p = y}) {v : V(r)} (hv : v ∈ e.val.target)
    (g : Chart n X) (hg : (e.val.symm v).val ∈ g.val.source)
    (hpull : ∀ u t, b.val e v ![u,t] =
      w.val g (g.val (e.val.symm v).val)
        ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
          fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t]) :
    let k := Complex.normSq (LinearMap.det
      ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
    let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
    hb.volume.density e v =
      k * horizontalMixedDensity w Q w T (e.val.symm v).val *
        (inducedFiberVolume hw.volume A hA).density e v := by
  intro k Q
  let x := (e.val.symm v).val
  let L := LinearMap.toMatrix' (fderiv ℂ (fun t ↦ g.val (e.val.symm t).val) v).toLinearMap
  let R := LinearMap.toMatrix' (fderiv ℂ (q ∘ g.val.symm) (g.val x)).toLinearMap
  let D := fderiv ℂ (g.val ∘ (A e).symm) (A e x)
  let J := LinearMap.toMatrix' (D.toLinearMap.comp
    ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
  let G := metricMatrix w g (g.val x)
  let H := (Jᴴ * G * J).submatrix σ.symm σ.symm
  have hz := g.val.map_source hg
  have hxs : x ∈ (A e).source := ((hA e).2.2.1 _).mp (e.val.map_target hv)
  have hR : R * J = LinearMap.toMatrix' (horizontalProjection σ).toLinearMap ∧
      (∀ i j, J i (σ.symm (.inr j)) = L i j) ∧
      Complex.normSq J.det = k * Complex.normSq (canonicalTransition (A e) g.val x) :=
    adapted_frame_of_fiber_slice σ (A e) e.val (hA e) g hv hg
      ((hq g _ hz).differentiableAt (by simp))
  have hQ : (Jᴴ * metricMatrix Q g (g.val x) * J).submatrix σ.symm σ.symm =
      fromBlocks 1 0 0 0 := by
    have h := projection_blocks σ (1 : M(d))
    dsimp only at h
    rw [← hR.1, conjTranspose_mul, Matrix.mul_one] at h
    rw [show metricMatrix Q g (g.val x) = Rᴴ * R from metricMatrix_flat_pullback q hq g hz]
    simpa only [Matrix.mul_assoc] using h
  have hB : H.toBlocks₁₂ᴴ = H.toBlocks₂₁ := by
    have hH : H.PosSemidef :=
      ((hw.posDef g hz).posSemidef.conjTranspose_mul_mul_same J).submatrix σ.symm
    exact Matrix.ext fun i j ↦ hH.isHermitian.apply (.inr i) (.inl j)
  have hH : H = fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₁₂ᴴ H.toBlocks₂₂ := by
    rw [hB, H.fromBlocks_toBlocks]
  have hF : H.toBlocks₂₂ = metricMatrix b e v := by
    rw [metricMatrix_eq_of_form_pullback e g hz _ hpull]
    change H.toBlocks₂₂ = Lᴴ * G * L
    ext i j
    change (Jᴴ * G * J) (σ.symm (.inr i)) (σ.symm (.inr j)) = _
    simp only [Matrix.mul_apply, conjTranspose_apply, hR.2.1]
  have hD : H.toBlocks₂₂.PosDef := hF.symm ▸ hb.posDef e hv
  have hmix := hw.horizontalMixedDensity_vertical σ T hT g hz J Q w hQ hH hD
  have hdet : (Jᴴ * G * J).det.re = Complex.normSq J.det * G.det.re := by
    have h : (Jᴴ * G * J).det = (Complex.normSq J.det : ℂ) * G.det := by
      rw [det_mul, det_mul, det_conjTranspose, Complex.star_def, Complex.normSq_eq_conj_mul_self]
      exact mul_right_comm _ _ _
    rw [h, Complex.re_ofReal_mul]
  rw [g.val.left_inv hg, hF, hdet, hR.2.2] at hmix
  rw [hb.volume_apply _ hv, ← hmix, inducedFiberVolume_density hw.volume A hA e hv,
    hw.volume.atlasDensity_eq (hA e).1 hxs g hg, hw.volume_apply _ hz]
  change _ = k * horizontalMixedDensity w Q w T x *
    (Complex.normSq (canonicalTransition (A e) g.val x) * G.det.re)
  ac_rfl

/-- Weighting the induced relative canonical measure by the full
horizontal coefficient recovers precisely the restricted metric volume.
This identity holds on each fiber, including a zero-dimensional one. -/
theorem IsPositiveForm.fiber_vertical_measure
    [IsManifold I(r) ω {p // q p = y}] [T2Space {p // q p = y}]
    [SigmaCompactSpace {p // q p = y}] (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    (A : Chart r {p // q p = y} → OpenPartialHomeomorph X V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
    (hb : IsPositiveForm b)
    (hpull : ∀ (e : Chart r {p // q p = y}) (g : Chart n X) v,
      v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
      ∀ u t, b.val e v ![u,t] =
        w.val g (g.val (e.val.symm v).val)
          ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
            fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t]) :
    letI : MeasurableSpace {p // q p = y} := borel _
    let k := Complex.normSq (LinearMap.det
      ((orderedSplit σ).trans P.symm).toLinearEquiv.toLinearMap)
    let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
    hb.measureOfVolume hb.volume =
      ENNReal.ofReal k • (hb.measureOfVolume (inducedFiberVolume hw.volume A hA)).withDensity
        (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x.val)) := by
  intro k Q
  let : MeasurableSpace {p // q p = y} := borel _
  let Ω := inducedFiberVolume hw.volume A hA
  rw [← scaleVolume_logRatio hb.volume Ω, hb.measureOfVolume_scaleVolume,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  let e := achart V(r) x
  let g := achart V(n) x.val
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hv := e.val.map_source hx
  have hg : (e.val.symm (e.val x)).val ∈ g.val.source := by
    rw [e.val.left_inv hx]
    exact mem_chart_source _ _
  have hlog := volumeLogRatio_chart hb.volume Ω e hv
  have hd := hw.fiber_vertical_density σ T hT hq A hA hb e hv g hg (hpull e g _ hv hg)
  rw [e.val.left_inv hx] at hlog hd
  change ENNReal.ofReal (Real.exp (volumeLogRatio hb.volume Ω x)) =
    ENNReal.ofReal k * ENNReal.ofReal (horizontalMixedDensity w Q w T x.val)
  rw [hlog, Real.exp_log (div_pos (hb.volume.positive _ _ hv) (Ω.positive _ _ hv)), hd,
    mul_div_cancel_right₀ _ (Ω.positive _ _ hv).ne', ENNReal.ofReal_mul (Complex.normSq_nonneg _)]

end LeanGeometry.Kahler
