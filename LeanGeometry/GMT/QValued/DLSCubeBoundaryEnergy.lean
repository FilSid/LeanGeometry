module

public import LeanGeometry.GMT.QValued.DLSCubePolar
public import LeanGeometry.GMT.QValued.DLSSphereTangency
import LeanGeometry.GMT.QValued.DLSSliceScalar

/-!
# Sobolev boundary data and physical Dirichlet energy on a cube

Use the global radial graph over the unit sphere, including across the
seams of the faces. On the sector of a face with normal ±eᵢ, write
h = ‖θ‖∞ = |θᵢ| and t = R/h. The surface element in this chart is
t^d/h times the spherical element. Differentiating the inverse chart
in a physical face direction eⱼ gives (eⱼ − θⱼ θ)/t for j ≠ i.
Consequently the energy in angular coordinates has weight
(t^d/h)/t² = (R^d/R²) h/h^d and omits the normal coordinate i.
We assign seams to the first maximizing index.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {d : ℕ} {R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "M" => ((d+1:ℕ):ℝ)
local notation "H" => dlsCubeGauge
variable {x y : Source (d+1)}
attribute [local instance] matchingMetric
local instance cubeMatchingBorel (Q n : ℕ) :
    MeasurableSpace (Sym (Source n) Q) := borel _

variable {n Q : ℕ} {F D : ℝ} {φ : Source (d+1) → Sym (Source n) Q}
local notation "I" => Fin (d+1)
local notation "Z" => Sym (Source n) Q
local notation "𝒞" => dlsOpenCube x R
local notation "ν" => dlsBoundaryMeasure 𝒞

/-- Simultaneous Sobolev regularity across faces, with the ambient
representative square-integrable for surface Hausdorff measure. -/
@[expose] def MemCubeBoundarySobolev (x : X) (R : ℝ) (φ : X → Z) : Prop :=
  AEMeasurable φ (dlsBoundaryMeasure (dlsOpenCube x R)) ∧
    (∀ T, MemLp (fun y => matchingDist (φ y) T) 2 (dlsBoundaryMeasure (dlsOpenCube x R))) ∧
    MemSphereSobolev 2 (φ ∘ dlsCubePolar x R)

/-- Sector of the two opposite faces normal to the i-th axis. -/
@[expose] def dlsCubeSector (i : I) : Set S :=
  {θ | |θ.val i| = H θ ∧ ∀ j, j < i → |θ.val j| < H θ}

/-- Energy density in the angular chart, with the scale factor R^(d−2)
kept outside the integral. -/
@[expose] def dlsCubeAngularDensity (b : I → S → ℝ) (θ : S) :=
  (∑ i, (dlsCubeSector i).indicator
    (fun z => ∑ j ∈ Finset.univ.erase i, b j z ^ 2) θ) * (H θ / H θ ^ d)

/-- Tangential Dirichlet energy of boundary values on the cube. -/
@[expose] def HasCubeBoundaryEnergy (x : X) (R : ℝ) (φ : X → Z) (F : ℝ) : Prop :=
  MemCubeBoundarySobolev x R φ ∧
    ∃ b, IsLeastSphereSobolevBound 2 (φ ∘ dlsCubePolar x R) b ∧
      F = R^d / R^2 * ∫ θ, dlsCubeAngularDensity b θ ∂σ

private theorem sector_measurable (i : I) : MeasurableSet (dlsCubeSector i) := by
  have hc (j : I) : Continuous (fun θ : S => |θ.val j|) :=
    ((EuclideanSpace.proj j : X →L[ℝ] ℝ).continuous.comp continuous_subtype_val).abs
  have hh : Continuous (fun θ : S => H θ) := dlsCubeGauge_lipschitz.continuous
  change MeasurableSet ({θ : S | |θ.val i| = H θ} ∩
    {θ : S | ∀ j : I, j < i → |θ.val j| < H θ})
  refine (isClosed_eq (hc i) hh).measurableSet.inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (isOpen_lt (hc j) hh).measurableSet

private theorem sector_exists (θ : S) : ∃ i, θ ∈ dlsCubeSector i := by
  let s := Finset.univ.filter fun i : I => |θ.val i| = H θ
  have hs : s.Nonempty := by
    by_contra hn
    have h (i : I) : dist (θ.val i) 0 < H θ := by
      rw [Real.dist_eq,sub_zero]
      exact lt_of_le_of_ne (norm_le_pi_norm θ.val.ofLp i) (fun h => hn ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h⟩⟩)
    have ht : dist θ.val.ofLp 0 < H θ := (dist_pi_lt_iff (dlsCubeGauge_pos θ)).mpr h
    rw [dist_zero_right] at ht
    exact (lt_irrefl _ ht)
  refine ⟨s.min' hs,(Finset.mem_filter.mp (s.min'_mem hs)).2,fun j hj => ?_⟩
  exact lt_of_le_of_ne (norm_le_pi_norm θ.val.ofLp j) (fun h => hj.not_ge
    (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))

private theorem density_integrable {u : S → Z} {b : I → S → ℝ}
    (hb : IsSphereSobolevBound 2 u b) :
    Integrable (dlsCubeAngularDensity b) σ := by
  have hh : Continuous (fun θ : S => H θ) := dlsCubeGauge_lipschitz.continuous
  apply dls_sphere_integrable_mul _ (hh.div (hh.pow d)
    (fun θ => pow_ne_zero _ (dlsCubeGauge_pos θ).ne'))
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ (fun j _ => (hb.1 j).1.integrable_sq)).indicator
      (sector_measurable i)

theorem MemCubeBoundarySobolev.existsUnique_energy (h : MemCubeBoundarySobolev x R φ) :
    ∃! F, HasCubeBoundaryEnergy x R φ F := by
  obtain ⟨b,hb⟩ := h.2.2.exists_least_bound
  refine ⟨_,⟨h,b,hb,rfl⟩,?_⟩
  rintro _ ⟨_,c,hc,rfl⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (hc.2 b hb.1),ae_all_iff.mpr (hb.2 c hc.1)] with θ h₁ h₂
  unfold dlsCubeAngularDensity
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : θ ∈ dlsCubeSector i
  · rw [indicator_of_mem hi,indicator_of_mem hi]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun t : ℝ => t^2)
      (le_antisymm (h₁ j) (h₂ j)))
  · rw [indicator_of_notMem hi,indicator_of_notMem hi]

private theorem density_lower (hd : 2 ≤ d+1) {u : S → Z} {b : I → S → ℝ}
    (hb : IsLeastSphereSobolevBound 2 u b) :
    ∀ᵐ θ : S ∂σ, ∑ i, b i θ ^ 2 ≤ (1+M^2) * dlsCubeAngularDensity b θ := by
  filter_upwards [hb.erase] with θ hθ
  obtain ⟨i,hi⟩ := sector_exists θ
  let A (j : I) := ∑ k ∈ Finset.univ.erase j, b k θ ^ 2
  have hA (j : I) : 0 ≤ A j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : b i θ ^ 2 ≤ M^2 * A i := by
    have h₂ : 1 ≤ M * |θ.val i| := hi.1.symm ▸ dlsCubeGauge_bound θ
    calc
      _ ≤ (M * |θ.val i|)^2 * b i θ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₂)
      _ = M^2 * (θ.val i * b i θ)^2 := by rw [mul_pow,sq_abs,mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hθ i) (sq_nonneg _)
  have h₂ : A i ≤ dlsCubeAngularDensity b θ := by
    have hh := dlsCubeGauge_pos θ
    have hw : 1 ≤ H θ / H θ ^ d := by
      rw [le_div_iff₀ (by positivity),one_mul]
      exact pow_le_of_le_one hh.le (dlsCubeGauge_le θ) (by omega)
    unfold dlsCubeAngularDensity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw ?_)
    · rw [mul_one]
      refine (Finset.single_le_sum (f:=fun j => (dlsCubeSector j).indicator
        (fun z => ∑ k ∈ Finset.univ.erase j, b k z ^ 2) θ)
        (fun j _ => indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _)
        (Finset.mem_univ i)).trans' ?_
      rw [indicator_of_mem hi]
    · exact Finset.sum_nonneg fun _ _ =>
        indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact (add_le_add le_rfl h₁).trans (by
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity))

/-- Pullback to the round sphere controls the full angular energy,
including where the normal component of the face was omitted. -/
theorem HasCubeBoundaryEnergy.angular (hd : 2 ≤ d+1) (hR : 0 < R)
    (hf : HasCubeBoundaryEnergy x R φ F) :
    ∃ G, HasSphereDirichletEnergy 1 (φ ∘ dlsCubePolar x R) G ∧
      R^d / R^2 * G ≤ (1+M^2) * F := by
  obtain ⟨h,b,hb,rfl⟩ := hf
  refine ⟨_,⟨h.2.2,b,hb,rfl⟩,?_⟩
  simp only [one_pow,div_one,one_mul]
  rw [mul_left_comm (1 + M^2),← integral_const_mul (1+M^2)]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_finsetSum _ (fun j _ => (hb.1.1 j).1.integrable_sq))
    ((density_integrable hb.1).const_mul _) (density_lower hd hb)) (by positivity)

end LeanGeometry.QValued
