module

public import LeanGeometry.GMT.QValued.DLSCylinderComparison
public import LeanGeometry.GMT.QValued.DLSCylindricalTangent

/-!
# DLS Lemma 3.24, cylindrical blow-up and dimension reduction

A competitor on an arbitrary bounded open base is first pasted into a
larger ball, making the variation compactly supported. Comparison on long
cylinders now proves the minimizing property of the base, even on domains
with no boundary regularity.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {a b : ℝ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo a b)
local notation "P" => ℝ × X
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder a b U
local notation "λV" => volume.restrict (dlsCylinder a b U : Set Y)
variable {f : Source m → Sym (Source n) Q} {g h : Source (m+1) → Sym (Source n) Q}
variable [NeZero Q] [NeZero n]

/-- An entire cylindrical minimizer projects to a minimizer on every
bounded open subset of the base. -/
theorem dls_cylinder_minimizing
    (hm : ∀ Ω : Opens Y, IsBounded (Ω : Set Y) → IsDirMinimizing Ω (dlsCylLift f))
    (U : Opens X) (hU : IsBounded (U : Set X)) : IsDirMinimizing U f := by
  have hmem (A : Opens X) (hA : IsBounded (A : Set X)) : MemMetricSobolev A 2 f :=
    MemMetricSobolev.of_cylLift hA
      (hm (dlsCylinder 0 1 A) (dlsCylinder_bounded hA)).sobolev
  obtain ⟨D,hD,-⟩ := (hmem U hU).existsUnique_dirichletEnergy U.isOpen hU
  refine ⟨D,hD,fun v e hv ht => ?_⟩
  obtain ⟨R,hR⟩ := hU.closure.subset_ball (0:X)
  let A : Opens X := ⟨ball (0:X) R,isOpen_ball⟩
  have hs : U ≤ A := SetLike.coe_subset_coe.mp (subset_closure.trans hR)
  obtain ⟨E,hE,-⟩ := (hmem A isBounded_ball).existsUnique_dirichletEnergy A.isOpen isBounded_ball
  have hh := hE.paste (Ω:=A) isBounded_ball hs hD hv ht
  have he (x : X) (hx : x ∉ closure (U : Set X)) : dlsPaste U f v x = f x :=
    dlsPaste_of_notMem (fun h => hx (subset_closure h)) _ _
  have hh' := dls_cylinder_comparison (U:=A) isBounded_ball hm hU.isCompact_closure hR he hE hh
  linarith only [hh']

/-- The restriction to the coordinate hyperplane orthogonal to the first axis. -/
@[expose] def dlsCylBase (g : Y → Z) (x : X) : Z := g (C (0,x))

/-- Factorization and minimality, independent of the origin of the
translation symmetry. -/
theorem dls_axis_reduction
    (hm : ∀ Ω : Opens Y, IsBounded (Ω : Set Y) → IsDirMinimizing Ω h)
    (he : ∀ (y : Y) (s : ℝ), h (y + s • EuclideanSpace.single 0 1) = h y) :
    (∀ (s : ℝ) (x : X), h (C (s,x)) = dlsCylBase h x) ∧
    ∀ U : Opens X, IsBounded (U : Set X) → IsDirMinimizing U (dlsCylBase h) := by
  have h' (s : ℝ) (x : X) : h (C (s,x)) = dlsCylBase h x := by
    rw [dlsCylCons_split,he]
    rfl
  refine ⟨h',dls_cylinder_minimizing ?_⟩
  have hh : dlsCylLift (dlsCylBase h) = h := by
    funext y
    obtain ⟨⟨s,x⟩,rfl⟩ := (C).surjective y
    rw [dlsCylLift_cons,h']
  rwa [hh]

local notation "z₀" => ((1/2:ℝ) • EuclideanSpace.single 0 1 : Y)

/-- DLS Lemma 3.24. The normalized tangent at e₁/2 is zero on the entire
axis and factors through an entire minimizer in one lower dimension. -/
theorem dls_lemma_3_24 (hm : 2 ≤ m+1) {α : ℝ}
    (hmin : IsDirMinimizing ⟨ball (0:Y) 1,isOpen_ball⟩ g)
    (hc : ContinuousOn g (ball (0:Y) 1)) (hh : IsDLSHomogeneous g 0 1 α)
    (hD : 0 < dlsBallEnergy g 0 1) (hz : g z₀ = Sym.replicate Q 0) :
    ∃ β : ℝ, 0 < β ∧ HasDLSBlowupLimit g z₀ β ∧
      ∀ (r : ℕ → ℝ) (h : Y → Z), Tendsto r atTop (𝓝[>] (0:ℝ)) →
        TendstoLocallyUniformly (fun j => dlsBlowup g z₀ (r j)) h atTop →
        IsDLSTangent h β ∧ (∀ s : ℝ, h (s • EuclideanSpace.single 0 1) = Sym.replicate Q 0) ∧
          (∀ (s : ℝ) (x : X), h (C (s,x)) = dlsCylBase h x) ∧
          ∀ U : Opens X, IsBounded (U : Set X) → IsDirMinimizing U (dlsCylBase h) := by
  have hz' : z₀ ∈ ball (0:Y) 1 := by
    norm_num [mem_ball,norm_smul]
  obtain ⟨β,hβ,hl,he⟩ := dls_cylindrical_blowup hm hmin hc hh hD hz' hz
  refine ⟨β,hβ,hl,fun r h hr ht => ?_⟩
  obtain ⟨hh,h₁,h₂⟩ := he r h hr ht
  have hs (s : ℝ) : (2*s) • z₀ = s • EuclideanSpace.single 0 1 := by
    rw [smul_smul,show 2*s*(1/2) = s by ring]
  refine ⟨hh,fun s => by rw [← hs,h₁],dls_axis_reduction hh.minimizing ?_⟩
  intro y s
  rw [← hs,h₂]

end LeanGeometry.QValued
