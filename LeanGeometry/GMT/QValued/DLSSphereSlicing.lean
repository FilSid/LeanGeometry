module

public import LeanGeometry.GMT.QValued.DLSSliceFrame
public import LeanGeometry.GMT.QValued.DLSSphereProbes
import LeanGeometry.GMT.QValued.DLSSliceProbeGradient
import LeanGeometry.GMT.QValued.DLSBoundaryReconstruction
import LeanGeometry.GMT.QValued.MatchingTopology

/-! # Slicing Sobolev configurations by concentric spheres

For a.e. radius the restriction is a Sobolev configuration whose energy does
not exceed the integral of the tangential squared norm of the approximate
differential. The exceptional set can be chosen independently of the probe.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace ENNReal

variable {m : ℕ} {x : Source m} {r R : ℝ}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "e" => fun j : Fin m => EuclideanSpace.single j (1:ℝ)
attribute [local instance] matchingMetric
open TauCeti
open scoped NNReal

variable {n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

theorem dls_slice_majorant_energy (x : X) (hr : 0 < r)
    (L : X → Fin Q → X →L[ℝ] Source n) :
    r^(m-1) / r^2 * (∫ θ : S, ∑ j, dlsSliceMajorant x r L j θ ^ 2 ∂σ) =
      dlsTangentialEnergy x r L := by
  have he (θ : S) : ∑ j, dlsSliceMajorant x r L j θ ^ 2 =
      r^2 * (dlsSheetEnergy (L (x+r • θ.val)) -
        dlsNormalEnergy x (x+r • θ.val) (L (x+r • θ.val))) := by
    rw [← dls_sphere_frame_energy _ _ hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [dlsSliceMajorant,mul_pow,sq_abs,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [he]
  rw [integral_const_mul,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  rfl

variable [NeZero m]

theorem dls_sphere_slice_bound (hf : MemMetricSobolev (ball x R) 2 f)
    (hd : ∀ᵐ y ∂volume.restrict (ball x R), HasApproxQFDerivAt f (a y) (L y) y) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      IsSphereSobolevBound 2 (dlsSphereSlice x r f) (dlsSliceMajorant x r L) := by
  let : ProperSpace (Sym (Source n) Q) := matching_properSpace
  let : Nonempty (Sym (Source n) Q) := ⟨f x⟩
  let T := denseSeq (Sym (Source n) Q)
  have hT : DenseRange T := denseRange_denseSeq _
  have h (k : ℕ) : ∀ᵐ r ∂volume.restrict (Ioo 0 R),
      MemLp (fun θ => matchingDist (dlsSphereSlice x r f θ) (T k)) 2 σ ∧
      ∀ j, ∃ g : S → ℝ, MemLp g 2 σ ∧
        IsWeakSpherePartial (fun θ => matchingDist (dlsSphereSlice x r f θ) (T k)) g j ∧
        ∀ᵐ θ ∂σ, |g θ| ≤ dlsSliceMajorant x r L j θ := by
    obtain ⟨_,hb⟩ := hf.2.2
    obtain ⟨hu,hp⟩ := hb.2 (T k)
    choose g hg hw _ using hp
    let G : X → X := fun y => WithLp.toLp 2 (fun i => g i y)
    have hG : MemLp G 2 (volume.restrict (ball x R)) := MemLp.of_eval_piLp hg
    have hbound := dls_probe_directional_bound (Ω := ⟨ball x R,isOpen_ball⟩) (G := G)
      isBounded_ball hf hd (T k) hg hw
    filter_upwards [dls_scalar_sphere_restriction hu hG hw,dls_ae_spheres hbound]
      with r hs hh
    refine ⟨hs.1,fun j => ⟨_,(hs.2 j).1,(hs.2 j).2,?_⟩⟩
    filter_upwards [hh] with θ hθ
    rw [dlsSlicePartial,abs_mul]
    exact mul_le_mul_of_nonneg_left (hθ _) (abs_nonneg _)
  filter_upwards [ae_all_iff.mpr h,dls_slice_majorant_memLp hf hd] with r h' hm
  apply (dls_sphere_bound_iff_dense hf.1 hT).mpr
  refine ⟨fun j => ⟨hm j,Eventually.of_forall fun θ => ?_⟩,h'⟩
  exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- DLS spherical Sobolev restriction and tangential energy comparison,
in any positive source dimension and for any derivative labels. -/
theorem dls_sphere_slicing (hf : MemMetricSobolev (ball x R) 2 f)
    (hd : ∀ᵐ y ∂volume.restrict (ball x R), HasApproxQFDerivAt f (a y) (L y) y) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ D,
      HasSphereDirichletEnergy r (dlsSphereSlice x r f) D ∧ D ≤ dlsTangentialEnergy x r L := by
  filter_upwards [dls_sphere_slice_bound hf hd,ae_restrict_mem measurableSet_Ioo] with r hb hr
  have h : MemSphereSobolev 2 (dlsSphereSlice x r f) := by
    refine ⟨hf.1,?_,_,hb⟩
    let : ProperSpace (Sym (Source n) Q) := matching_properSpace
    let : Nonempty (Sym (Source n) Q) := ⟨f x⟩
    let : MeasurableSpace (Sym (Source n) Q) := borel _
    let : BorelSpace (Sym (Source n) Q) := ⟨rfl⟩
    exact dls_aemeasurable_of_dense_probes (denseSeq _) (denseRange_denseSeq _)
      (dlsSphereSlice x r f) fun _ => (hb.2 _).1.aemeasurable
  obtain ⟨D,hD,_⟩ := h.existsUnique_sphereEnergy r
  exact ⟨D,hD,(hD.le_of_bound hr.1.le hb).trans_eq (dls_slice_majorant_energy x hr.1 L)⟩

end LeanGeometry.QValued
