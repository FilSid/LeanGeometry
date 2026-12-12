module

public import LeanGeometry.GMT.QValued.DLSPolar
public import LeanGeometry.GMT.QValued.IntrinsicEnergy

/-!
# Weak tangential derivatives on the round unit sphere

In each ambient direction eⱼ the tangent field eⱼ − θⱼ θ has divergence
−(m−1) θⱼ. Testing against restrictions of smooth ambient functions
gives a definition without any choice of local coordinates. On spheres of
radius R the weak derivative on the unit sphere is R times the physical one.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology

variable {m : ℕ}
local notation "X" => Source m
local notation "S" => (sphere (0 : X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

/-- Projection of the j-th unit vector to the tangent plane of the sphere. -/
@[expose] def dlsSphereVector (j : Fin m) (θ : S) : X :=
  EuclideanSpace.single j 1 - θ.val j • θ.val

/-- Distributional derivative on the sphere along the projected coordinate vector. -/
@[expose] def IsWeakSpherePartial (u g : S → ℝ) (j : Fin m) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
    (∫ θ : S, g θ * φ θ.val ∂σ) =
      ∫ θ : S, u θ * (((m : ℝ) - 1) * θ.val j * φ θ.val -
        fderiv ℝ φ θ.val (dlsSphereVector j θ)) ∂σ

variable {Q : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Simultaneous bounds for weak tangential derivatives of all distance probes. -/
@[expose] def IsSphereSobolevBound (p : ℝ≥0∞) (u : S → Sym E Q)
    (b : Fin m → S → ℝ) : Prop :=
  (∀ j, MemLp (b j) p σ ∧ 0 ≤ᵐ[σ] b j) ∧
  ∀ T : Sym E Q,
    MemLp (fun θ => matchingDist (u θ) T) p σ ∧
    ∀ j, ∃ g : S → ℝ, MemLp g p σ ∧
      IsWeakSpherePartial (fun θ => matchingDist (u θ) T) g j ∧
      ∀ᵐ θ ∂σ, |g θ| ≤ b j θ

/-- Metric Sobolev class on the unit sphere. -/
@[expose] def MemSphereSobolev (p : ℝ≥0∞) (u : S → Sym E Q) : Prop :=
  letI := matchingMetric Q E
  letI : MeasurableSpace (Sym E Q) := borel (Sym E Q)
  1 ≤ p ∧ AEMeasurable u σ ∧ ∃ b, IsSphereSobolevBound p u b

/-- The least tangential derivative bounds on the unit sphere. -/
@[expose] def IsLeastSphereSobolevBound (p : ℝ≥0∞) (u : S → Sym E Q)
    (b : Fin m → S → ℝ) : Prop :=
  IsSphereSobolevBound p u b ∧ ∀ c, IsSphereSobolevBound p u c → ∀ j, b j ≤ᵐ[σ] c j

/-- Tangential energy on a sphere of radius R, for boundary values parametrized
by the unit direction θ at x + R θ. The surface factor is R^(m−1), while
the physical tangential derivative is 1/R times the unit-sphere derivative. -/
@[expose] def HasSphereDirichletEnergy (R : ℝ) (u : S → Sym E Q) (D : ℝ) : Prop :=
  MemSphereSobolev 2 u ∧ ∃ b, IsLeastSphereSobolevBound 2 u b ∧
    D = R^(m-1) / R^2 * ∫ θ : S, ∑ j, b j θ ^ 2 ∂σ

/-- Parametrization of the sphere of radius R centered at x by the unit sphere. -/
@[expose] def dlsSphereSlice {Z : Type*} (x : X) (R : ℝ) (u : X → Z) (θ : S) : Z :=
  u (x + R • θ.val)

end LeanGeometry.QValued
