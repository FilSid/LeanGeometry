module
import PaperLib.Geometry.BrakkeFlow.FlatBrakkeFlow
open MeasureTheory PaperLib.MeasureTheory
open scoped ENNReal
example (n : ℕ) (I : Set ℝ) :
    IsCyclicIntegralBrakkeFlow n I
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  isCyclicIntegralBrakkeFlow_flatPlane n I
#print axioms MeasureTheory.isCyclicIntegralBrakkeFlow_flatPlane

theorem plane_density_one_iff (n : ℕ)
    (X : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    brakkeGaussianDensity n
        (fun _ ↦ μHE[n].restrict
          (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        X = 1 ↔ X.1 ∈ coordPlaneSubmodule (n + 1) n := by
  constructor
  · intro h
    by_contra hx
    rw [brakkeGaussianDensity_flatPlane_eq_zero_of_notMem n (X₀ := X) hx] at h
    exact zero_ne_one h
  · exact brakkeGaussianDensity_flatPlane_eq_one n (X₀ := X)
#print axioms plane_density_one_iff
