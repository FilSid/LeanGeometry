module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFormula

/-! # Holomorphic change of variables for two positive volumes

Transport a source chart through the given biholomorphism. The squared
complex determinant in the density law becomes the transition multiplier
of the target volume in this chart. This works for noncompact spaces.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter Set IsManifold
open scoped Manifold ContDiff ENNReal

universe u
variable {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [T2Space X] [SigmaCompactSpace X] [T2Space Y] [SigmaCompactSpace Y]
    {w : ↥(closedForms n X)} {b : ↥(closedForms n Y)}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "E" => EuclideanSpace ℂ (Fin n)

/-- The chartwise complex Jacobian law for a biholomorphism gives the
corresponding equality of measures with a constant normalization. -/
theorem IsPositiveForm.measureOfVolume_eq_map_of_biholomorphic
    (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (Ω : PositiveVolume n X) (Θ : PositiveVolume n Y)
    (L : X ≃ₜ Y) (hL : ContMDiff I I ω L) (hi : ContMDiff I I ω L.symm)
    {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ (e : Chart n X) (j : Chart n Y) z, z ∈ e.val.target →
      L (e.val.symm z) ∈ j.val.source →
      let F := j.val ∘ L ∘ e.val.symm
      let J := LinearMap.toMatrix' (fderiv ℂ F z).toLinearMap
      Ω.density e z = k * (Complex.normSq J.det * Θ.density j (F z))) :
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    hw.measureOfVolume Ω = ENNReal.ofReal k • (hb.measureOfVolume Θ).map L.symm := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact V X
  obtain ⟨c,_,hc⟩ := exists_measureOfVolume_maximalChart_density n
  have hloc (x : X) : (hw.measureOfVolume Ω).restrict (chartAt V x).source =
      (ENNReal.ofReal k • (hb.measureOfVolume Θ).map L.symm).restrict (chartAt V x).source := by
    let e := achart V x
    let u := (e.val.symm.transHomeomorph L).symm
    have he : e.val ∈ maximalAtlas I ω X := subset_maximalAtlas e.property
    have hu : u ∈ maximalAtlas I ω Y := by
      refine u.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · exact (contMDiffOn_of_mem_maximalAtlas he).comp hi.contMDiffOn (fun _ hy ↦ hy)
      exact hL.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)
    let A := maximalEuclideanChart e.val
    let B := maximalEuclideanChart u
    let v := fun y : E ↦ ENNReal.ofReal (c * Ω.atlasDensity e.val (A.symm y))
    let v' := fun y : E ↦ ENNReal.ofReal (c * Θ.atlasDensity u (B.symm y))
    let m := (MeasureTheory.volume.restrict A.target).withDensity v
    let m' := (MeasureTheory.volume.restrict A.target).withDensity v'
    have hη : m = ENNReal.ofReal k • m' := by
      unfold m m'
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem A.open_target.measurableSet] with y hy
      let z := (euclideanModelEquiv n).symm y
      have hz : z ∈ e.val.target := hy
      have hx : A.symm y ∈ e.val.source := A.map_target hy
      have hy' : B.symm y ∈ u.source := B.map_target hy
      let j := achart V (B.symm y)
      have hj : B.symm y ∈ j.val.source := mem_chart_source _ _
      have h₁ : e.val (A.symm y) = z := e.val.right_inv hz
      have h₂ : u (B.symm y) = z := u.right_inv hz
      have hd := h e j z hz hj
      dsimp only at hd
      rw [LinearMap.det_toMatrix'] at hd
      have ht : Ω.atlasDensity e.val (A.symm y) = k * Θ.atlasDensity u (B.symm y) := by
        rw [Ω.atlasDensity_eq he hx e hx,canonicalTransition_self hx,map_one,one_mul,h₁,
          Θ.atlasDensity_eq hu hy' j hj,canonicalTransition,h₂]
        exact hd
      change v y = ENNReal.ofReal k * v' y
      unfold v v'
      rw [ht,mul_left_comm,ENNReal.ofReal_mul hk]
    have hB : AEMeasurable B.symm m' :=
      (B.symm.continuousOn.aemeasurable B.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hfun : L.symm ∘ B.symm = A.symm := funext fun y ↦ L.symm_apply_apply (A.symm y)
    have hA : AEMeasurable A.symm m' := by
      rw [← hfun]
      exact L.symm.continuous.measurable.comp_aemeasurable hB
    rw [Measure.restrict_smul,Measure.restrict_map L.symm.continuous.measurable
      (chartAt V x).open_source.measurableSet,
      show (hw.measureOfVolume Ω).restrict (chartAt V x).source = m.map A.symm from hc hw Ω _ he,
      show (hb.measureOfVolume Θ).restrict (L.symm ⁻¹' (chartAt V x).source) =
        m'.map B.symm from hc hb Θ _ hu,hη,Measure.map_smul _ hA,
      L.symm.continuous.measurable.aemeasurable.map_map_of_aemeasurable hB,hfun]
  obtain ⟨s,hs,hcov⟩ : ∃ s : Set X, s.Countable ∧ ⋃ x ∈ s, (chartAt V x).source = univ :=
    countable_cover_nhds_of_sigmaCompact fun x : X ↦ chart_source_mem_nhds V x
  have : Countable s := hs.to_subtype
  have hfull := Measure.restrict_iUnion_congr.mpr (fun x : s ↦ hloc x.val)
  rwa [iUnion_subtype,hcov,Measure.restrict_univ,Measure.restrict_univ] at hfull

end LeanGeometry.Kahler
