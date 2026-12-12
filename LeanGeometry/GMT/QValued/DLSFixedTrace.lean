module

public import LeanGeometry.GMT.QValued.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-! # The fixed trace class for the Q-valued Dirichlet problem

De Lellis–Spadaro, arXiv:0803.0060v4, Definition 0.7 and (2.10).
The variational formulation tests equality modulo the closure of smooth
compactly supported functions in scalar W¹,² for every distance probe.
It makes sense on arbitrary open sets. Identifying this quotient with
boundary values is a separate scalar trace-kernel theorem.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter
variable {m Q : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Scalar zero boundary values in the variational sense. -/
@[expose] def HasZeroProbeTrace (Ω : Opens (Source m)) (u : Source m → ℝ) : Prop :=
  ∃ w : TauCeti.W1p0 volume Ω 2, (TauCeti.W1p0.valueL w : Source m → ℝ)
    =ᵐ[volume.restrict (Ω : Set (Source m))] u

/-- The scalar distance differences have zero Sobolev trace for every
configuration, with the null set allowed to depend on that configuration. -/
@[expose] def SameSobolevTrace (Ω : Opens (Source m))
    (f g : Source m → Sym E Q) : Prop :=
  ∀ T, HasZeroProbeTrace Ω (fun x => matchingDist (f x) T - matchingDist (g x) T)

end LeanGeometry.QValued
