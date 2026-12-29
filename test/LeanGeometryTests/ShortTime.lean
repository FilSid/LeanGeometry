module

import LeanGeometry.KahlerRicciFlow.PerturbedPotential
import Mathlib.Util.AssertNoSorry

open KAWA Filter Set LeanGeometry
open scoped Topology Manifold ContDiff ENNReal

section Graph

variable {P Q : Type*} {a b : Q → P} {d : Q → ℝ}

example : CompleteSpace ↥(holderGraph a b d) := inferInstance

example (u v : ↥(holderGraph a b d)) (h : ∀ p, u.val.1 p = v.val.1 p) : u = v :=
  holderGraph.ext h

example (u : ↥(holderGraph a b d)) {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ (∀ p, ‖u.val.1 p‖ ≤ C) ∧
      (∀ q, ‖(u.val.1 (a q) - u.val.1 (b q)) / d q‖ ≤ C) :=
  holderGraph.norm_le_iff u hC

example (f : P → ℝ) (C : ℝ) (hf : ∀ p, ‖f p‖ ≤ C)
    (hd : ∀ q, ‖(f (a q) - f (b q)) / d q‖ ≤ C) :
    ∃ u : ↥(holderGraph a b d), ∀ p, u.val.1 p = f p :=
  holderGraph.exists_of_bound f hf hd

end Graph

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

section Forcing

variable {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)}
  {α : ℝ} {H : X × ℝ → ℝ}
  (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))

example : CompleteSpace ↥(chartForcing s e K α) := inferInstance

include hc in
example :
    (∃ u : ↥(chartForcing s e K α), ∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) ↔
      (∑ i ∈ s, chartParabolicSize (K i) 0 α (fun t z ↦ H ((e i).val.symm z,t))) < ⊤ :=
  exists_chartForcing_iff hc

include hc in
example (u : ↥(chartForcing s e K α)) (hu : ∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) :
    ENNReal.ofReal ‖u‖ ≤ ∑ i ∈ s, chartParabolicSize (K i) 0 α
      (fun t z ↦ H ((e i).val.symm z,t)) :=
  chartForcing_norm_le hc u hu

example (u : ↥(chartForcing s e K α)) (hu : ∀ p : X × ↥J, u.val.1 p = H (p.1,p.2))
    (i : X) (hi : i ∈ s) :
    chartParabolicSize (K i) 0 α (fun t z ↦ H ((e i).val.symm z,t)) ≤
      ENNReal.ofReal ‖u‖ + ENNReal.ofReal ‖u‖ :=
  chartParabolicSize_le_norm u hu i hi

include hc in
example {S : ℝ} (hS : 1 < S) (hH : SmoothScalarFamily (n := n) H S)
    (hz : ∀ x, H (x,0) = 0) (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hp : 0 < α) (hl : α < 1) :
    ∃ u : ↥(chartForcing s e K α), (∀ p : X × ↥J, u.val.1 p = H (p.1,p.2)) ∧
      ∃ v : ℝ → ↥(chartForcing s e K α),
        (∀ ε, 0 ≤ ε → ∀ p : X × ↥J,
          (v ε).val.1 p = if p.2.val ≤ ε then 0 else H (p.1,p.2.val-ε)) ∧
        Tendsto v (𝓝[>] 0) (𝓝 u) :=
  hH.exists_chartForcing_shift hc hS hz hK hp hl

end Forcing

section Perturb
variable {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)}
  {α : ℝ} {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

example {H : X × ℝ → ℝ} {S : ℝ} (hH : SmoothScalarFamily (n := n) H S)
    (hS : 1 < S) (hz : ∀ x, H (x,0) = 0)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1)
    {F : E → ↥(chartForcing s e K α) × B} {a : E}
    (ha : ∀ p : X × ↥J, (F a).1.val.1 p = H (p.1,p.2)) (htr : (F a).2 = 0)
    {L : E ≃L[ℝ] ↥(chartForcing s e K α) × B}
    (hD : HasStrictFDerivAt F (L : E →L[ℝ] _) a) {U : Set E} (hU : U ∈ 𝓝 a) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ φ ∈ U, (F φ).2 = 0 ∧
      (∀ p : X × ↥J, (F φ).1.val.1 p = if p.2.val ≤ ε then 0 else H (p.1,p.2.val-ε)) ∧
      ∀ p : X × ↥J, p.2.val ≤ ε → (F φ).1.val.1 p = 0 :=
  perturb_chartForcing hH hS hz hc hK hα hl ha htr hD hU

end Perturb

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ : ↥(closedForms n X)}

example (h : IsKahler w₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ J, IsKahler (c • w₀ + t • (-ricciForm w₀ h)) :=
  exists_unit_background h

example {w : ℝ → ↥(closedForms n X)} {T c : ℝ} (hw : IsKahlerRicciFlow w₀ w T)
    (hc : 0 < c) :
    IsKahlerRicciFlow (c • w₀) (fun t ↦ c • w (c⁻¹*t)) (c*T) := hw.dilate hc

example (g₀ : KahlerMetric n X) {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {u : X × ℝ → ℝ} (hu : SmoothScalarFamily (n := n) u T)
    (hz : ∀ x, u (x,0) = 0)
    (heq : ∀ t ∈ Ico 0 T, ∀ (e : Chart n X) z, z ∈ e.val.target →
      HasDerivWithinAt (fun s ↦ u (e.val.symm z,s))
        (Real.log ((n.factorial : ℝ) *
          (metricMatrix (c • g₀.val) e z + t • metricMatrix (-ricciForm g₀.val g₀.property) e z +
            leviMatrix (fderiv ℝ (fderiv ℝ (fun y ↦ u (e.val.symm y,t))) z)).det.re /
          (kahlerVolume (c • g₀.val) (g₀.property.smul hc)).density e z)) (Ico 0 T) t) :
    ∃! g, SolvesKRF (mul_pos (inv_pos.mpr hc) hT) g₀ g :=
  solvesKRF_of_dilated_log g₀ hc hT hu hz heq

assert_no_sorry LeanGeometry.holderGraph
assert_no_sorry LeanGeometry.holderGraph_completeSpace
assert_no_sorry LeanGeometry.holderGraph.ext
assert_no_sorry LeanGeometry.holderGraph.norm_le_iff
assert_no_sorry LeanGeometry.holderGraph.exists_of_bound
assert_no_sorry KAWA.chartForcing
assert_no_sorry KAWA.chartForcing_completeSpace
assert_no_sorry KAWA.chartForcing_norm_le
assert_no_sorry KAWA.chartParabolicSize_le_norm
assert_no_sorry KAWA.exists_chartForcing_iff
assert_no_sorry KAWA.SmoothScalarFamily.exists_chartForcing_shift
assert_no_sorry KAWA.perturb_chartForcing
assert_no_sorry KAWA.exists_unit_background
assert_no_sorry KAWA.exists_trial_chartForcing
assert_no_sorry KAWA.IsKahlerRicciFlow.dilate
assert_no_sorry KAWA.solvesKRF_of_dilated_log

-- A single smooth trial, with the actual residual in every indicated Banach space.
example (h₀ : IsKahler w₀) :
    ∃ (c : ℝ) (hc : 0 < c) (s : Finset X) (e : X → Chart n X)
      (K : X → Set (Fin n → ℂ)),
      (∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) ∧
      (∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) ∧
      ∃ S : ℝ, 1 < S ∧ ∃ u : ℝ → C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯,
        SmoothScalarFamily (n := n) (fun p : X × ℝ ↦ u p.2 p.1) S ∧ u 0 = 0 ∧
        let w := fun t : ℝ ↦ c • w₀ + t • (-ricciForm w₀ h₀) + ddC n X (u t)
        let Ω := kahlerVolume (c • w₀) (h₀.smul hc)
        let R : X × ℝ → ℝ := fun p ↦ derivWithin (fun r ↦ u r p.1) (Ico 0 S) p.2 -
          kahlerLog (w p.2) Ω p.1
        (∀ t ∈ Ico 0 S, IsKahler (w t)) ∧ SmoothScalarFamily (n := n) R S ∧
        (∀ x, R (x,0) = 0) ∧
        ∀ α : ℝ, 0 < α → α < 1 →
          ∃ f : ↥(chartForcing s e K α), (∀ p : X × ↥J, f.val.1 p = R (p.1,p.2)) ∧
          ∃ g : ℝ → ↥(chartForcing s e K α),
            (∀ ε, 0 ≤ ε → ∀ p : X × ↥J,
              (g ε).val.1 p = if p.2.val ≤ ε then 0 else R (p.1,p.2.val-ε)) ∧
            Tendsto g (𝓝[>] 0) (𝓝 f) :=
  exists_trial_chartForcing h₀
