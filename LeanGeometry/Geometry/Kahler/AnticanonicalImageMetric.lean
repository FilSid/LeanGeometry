module

public import LeanGeometry.Geometry.Kahler.AnticanonicalImage
public import LeanGeometry.Geometry.Kahler.PrimitiveAtlasVolume

/-! # The Hermitian metric of the anticanonical tensor

A positive volume on the total space is the squared norm of its dual
canonical frame. A positive volume on the fiber gives the reciprocal
squared norm on its canonical frame. The resulting norm on their
tensor product is independent of both choices of coordinate charts.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex IsManifold Module
open scoped ContDiff Manifold TensorProduct

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n r : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(r) N]
    [IsManifold I(n) ω X] [IsManifold I(r) ω N]
    (Θ : PositiveVolume n X) (Γ : PositiveVolume r N)

/-- The pointwise squared norm on the tensor product of the canonical
line of the fiber and the anticanonical line of the total space. -/
@[expose] noncomputable def anticanonicalNormSq (p : N) (x : X)
    (s : CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) : ℝ :=
  normSq (anticanonicalCoeff (chartAt V(r) p) (chartAt V(n) x) p x s) *
    Θ.atlasDensity (chartAt V(n) x) x / Γ.atlasDensity (chartAt V(r) p) p

variable {p : N} {x : X} {u : OpenPartialHomeomorph N V(r)} {a : OpenPartialHomeomorph X V(n)}

/-- The Hermitian formula in any two maximal holomorphic charts. -/
theorem anticanonicalNormSq_eq
    (hu : u ∈ maximalAtlas I(r) ω N) (ha : a ∈ maximalAtlas I(n) ω X)
    (hp : p ∈ u.source) (hx : x ∈ a.source)
    (s : CanonicalLine r N p ⊗[ℂ] Dual ℂ (CanonicalLine n X x)) :
    anticanonicalNormSq Θ Γ p x s =
      normSq (anticanonicalCoeff u a p x s) * Θ.atlasDensity a x / Γ.atlasDensity u p := by
  have hU : chartAt V(r) p ∈ maximalAtlas I(r) ω N := chart_mem_maximalAtlas _
  have hA : chartAt V(n) x ∈ maximalAtlas I(n) ω X := chart_mem_maximalAtlas _
  have hP : p ∈ (chartAt V(r) p).source := mem_chart_source _ _
  have hX : x ∈ (chartAt V(n) x).source := mem_chart_source _ _
  have he := canonicalTransition_mul hU hu hU hP hp hP
  rw [canonicalTransition_self hP] at he
  have hn := (normSq_pos.mpr (left_ne_zero_of_mul_eq_one he)).ne'
  rw [anticanonicalNormSq, anticanonicalCoeff_change hU hu hA ha hP hp hX hx,
    map_mul, map_mul, Γ.atlasDensity_change hU hu hP hp, Θ.atlasDensity_change ha hA hx hX,
    mul_assoc, mul_assoc, mul_div_mul_left _ _ hn, mul_left_comm]

/-- A scalar times the adapted tensor frame has squared norm the
squared modulus times the exponential of the volume log ratio. -/
theorem anticanonicalNormSq_smul_frame (Ω : PositiveVolume r N)
    (e : Chart r N) (hp : p ∈ e.val.source)
    (ha : a ∈ maximalAtlas I(n) ω X) (hx : x ∈ a.source)
    (hΩ : Ω.density e (e.val p) = Θ.atlasDensity a x) (c : ℂ) :
    anticanonicalNormSq Θ Γ p x (c • (canonicalFrame e.val p ⊗ₜ[ℂ] anticanonicalFrame a x)) =
      normSq c * Real.exp (volumeLogRatio Ω Γ p) := by
  have hu := subset_maximalAtlas (I := I(r)) (n := ω) e.property
  have hz := e.val.map_source hp
  have he := volumeLogRatio_chart Ω Γ e hz
  rw [e.val.left_inv hp] at he
  rw [anticanonicalNormSq_eq Θ Γ hu ha hp hx, map_smul, anticanonicalCoeff_frame hu ha hp hx,
    smul_eq_mul, mul_one, Γ.atlasDensity_eq hu hp e hp, canonicalTransition_self hp,
    map_one, one_mul, he, Real.exp_log (div_pos (Ω.positive e _ hz) (Γ.positive e _ hz)),
    hΩ, ← mul_div_assoc]

end LeanGeometry.Kahler
