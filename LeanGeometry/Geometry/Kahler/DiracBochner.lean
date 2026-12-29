module

public import LeanGeometry.Geometry.Kahler.DiracBochnerSquare
public import LeanGeometry.Geometry.Kahler.DiracBochnerLift
import LeanGeometry.Geometry.Kahler.InverseMetric

/-! # Local weighted Kodaira–Bochner identity

In polyvector coordinates `lift (metricMatrix w e z)` is the pointwise exterior metric.
Absorbing the Chern connection into its derivative puts the second-order term in
divergence form. When `Ric + ddᶜ f = a • ω`, the remaining endomorphism is the degree times `a`.
This is a pointwise identity, before any integration by parts.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex LeanGeometry.Exterior
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u : (Fin n → ℂ) → (Finset (Fin n) → ℂ)} {L : (Fin n → ℂ) → ℝ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] {w : ↥(closedForms n X)}

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] {v : (Fin n → ℂ) → F}

private theorem partial_smooth (hv : ContDiffAt ℝ ∞ v z) (x : V) :
    ContDiffAt ℝ ∞ (fun y ↦ wirtinger v y x) z := by
  have hd := hv.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply contDiffAt_const).sub
    ((hd.clm_apply contDiffAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹

/-- The weighted holomorphic derivative preserves smoothness. -/
theorem weightedPartial_smooth (hL : ContDiffAt ℝ ∞ L z) (hv : ContDiffAt ℝ ∞ v z) (i : Fin n) :
    ContDiffAt ℝ ∞ (weightedPartial L i v) z :=
  (partial_smooth hv _).add
    ((partial_smooth (ofRealCLM.contDiff.contDiffAt.comp z hL) _).smul hv)

/-- The antiholomorphic derivative with raised index preserves smoothness. -/
theorem IsPositiveForm.raisedBar_smooth (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hv : ContDiffAt ℝ ∞ v z) (i : Fin n) :
    ContDiffAt ℝ ∞ (raisedBar (metricMatrix w e) i v) z := by
  refine ContDiffAt.sum fun j _ ↦ (hw.contDiffAt_inverse_metric_entry e hz i j).smul ?_
  have hd := hv.fderiv_right (m := ∞) (by simp)
  exact ((hd.clm_apply contDiffAt_const).add
    ((hd.clm_apply contDiffAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹

private theorem smooth_sum {Y : Fin n → V → W} (A : Fin n → Spin n)
    (hY : ∀ i, ContDiffAt ℝ ∞ (Y i) z) :
    ContDiffAt ℝ ∞ (fun y ↦ ∑ i, A i *ᵥ Y i y) z :=
  ContDiffAt.sum fun i _ ↦
    ((A i).mulVecLin.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp z (hY i)

/-- Local smoothness of the Dolbeault differential. -/
theorem IsPositiveForm.polyDolbeault_smooth (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (polyDolbeault (metricMatrix w e) u) z :=
  smooth_sum create (hw.raisedBar_smooth e hz hu)

/-- Local smoothness of the weighted codifferential. -/
theorem polyCodifferential_smooth (hL : ContDiffAt ℝ ∞ L z) (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (polyCodifferential L u) z :=
  (smooth_sum annihilate (weightedPartial_smooth hL hu)).neg

/-- Local smoothness of the weighted Dirac operator. -/
theorem IsPositiveForm.polyDirac_smooth (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hL : ContDiffAt ℝ ∞ L z)
    (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt ℝ ∞ (polyDirac (metricMatrix w e) L u) z :=
  (hw.polyDolbeault_smooth e hz hu).add (polyCodifferential_smooth hL hu)

end Smooth

open scoped ComplexOrder

/-- The matrix of the exterior connection in the holomorphic coordinate frame. -/
theorem IsPositiveForm.wirtinger_lift_metricMatrix (hw : IsPositiveForm w)
    (e : Chart n X) (hz : z ∈ e.val.target) (i : Fin n) :
    wirtinger (fun y ↦ lift (metricMatrix w e y)) z (Pi.single i 1) =
      lift (metricMatrix w e z) * infinitesimal (chernSymbol w e z i) :=
  wirtinger_lift_of_isUnit ((metricMatrix_smooth w e hz).differentiableAt (by simp))
    (hw.posDef e hz).isUnit _

private theorem partial_lift (hw : IsPositiveForm w) (e : Chart n X)
    (hz : z ∈ e.val.target) (L : V → ℝ) (hu : DifferentiableAt ℝ u z) (i : Fin n) :
    let G := metricMatrix w e
    weightedPartial L i (fun y ↦ lift (G y) *ᵥ u y) z =
      lift (G z) *ᵥ (infinitesimal (chernSymbol w e z i) *ᵥ u z + weightedPartial L i u z) := by
  intro G
  have hm : DifferentiableAt ℝ (fun y ↦ lift (G y)) z :=
    ((contDiff_lift n).contDiffAt.comp z (metricMatrix_smooth w e hz)).differentiableAt (by simp)
  rw [weightedPartial_mulVec L i hm hu, hw.wirtinger_lift_metricMatrix e hz,
    mulVec_add, mulVec_mulVec]

/-- Weighted Kodaira–Bochner identity for all exterior degrees in one chart.
The divergence term is ready for integration against a test vector and the
coordinate density `exp (chartLogWeight w f e z)`. -/
theorem IsPositiveForm.polyDirac_sq_of_ricci_add_ddC_eq [IsManifold 𝓘(ℂ, V) ω X]
    {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (hw : IsPositiveForm w)
    (hRic : hw.ricci + ddC n X f = a • w)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    lift (G z) *ᵥ polyDirac G L (polyDirac G L u) z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ raisedBar G i u y) z) +
      (a : ℂ) • (lift (G z) *ᵥ (Matrix.diagonal
        (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z)) := by
  intro G L
  rw [hw.polyDirac_sq_connection_of_ricci_add_ddC_eq hRic e hz hu,
    mulVec_add, mulVec_neg, mulVec_sum, mulVec_smul]
  refine congrArg₂ (· + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)) rfl
  exact (partial_lift hw e hz L (hw.raisedBar_differentiableAt e hz hu i) i).symm

/-- The Kähler–Ricci shrinker specialization of
`IsPositiveForm.polyDirac_sq_of_ricci_add_ddC_eq`. -/
theorem IsKahlerRicciShrinker.polyDirac_sq [IsManifold 𝓘(ℂ, V) ω X]
    [T3Space X] {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) (hz : z ∈ e.val.target) (hu : ContDiffAt ℝ 2 u z) :
    let G := metricMatrix w e
    let L := chartLogWeight w f e
    lift (G z) *ᵥ polyDirac G L (polyDirac G L u) z =
      -(∑ i, weightedPartial L i (fun y ↦ lift (G y) *ᵥ raisedBar G i u y) z) +
      (a : ℂ) • (lift (G z) *ᵥ (Matrix.diagonal
        (fun I : Finset (Fin n) ↦ (I.card : ℂ)) *ᵥ u z)) :=
  IsPositiveForm.polyDirac_sq_of_ricci_add_ddC_eq hs.positive hs.equation e hz hu

end LeanGeometry.Kahler
