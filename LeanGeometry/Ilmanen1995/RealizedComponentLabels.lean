module

public import LeanGeometry.Ilmanen1995.ComponentLabelPartition
public import LeanGeometry.Ilmanen1995.EmbeddedCutDisks

/-! # A single assignment of the marked measures to the chart labels

Keep the actual connected components of the original compact cuts. One
finite permutation is selected on a common subsequence, including when
multiple immersion sheets have the very same image.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped ContDiff ENNReal Manifold
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)

variable {M E J : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {S : ℕ → ProperImmersedSurfaceSlice M E}
    {m : ℕ} {p : E} {r s η : ℝ} {V : Fin m → Measure (SurfaceVarifoldPoint E)}

/-- One bijection identifies the limiting marks and the actual chart
labels on every member of the selected sequence. -/
@[expose] public def HasRealizedComponentLabels (S : ℕ → ProperImmersedSurfaceSlice M E)
    (p : E) (r s η : ℝ) {m : ℕ} (V : Fin m → Measure (SurfaceVarifoldPoint E))
    (U : ℕ → J → Set M) : Prop :=
  ∃ (e : Fin m ≃ J) (φ : ℕ → ℕ) (t : ℕ → ℝ) (D : ℕ → Fin m → Set M),
    StrictMono φ ∧ Tendsto t atTop (𝓝 s) ∧
    (∀ i, let X := S (φ i)
      t i ∈ Ioo (r/4) (r/2) ∧ X.IsComponentLabeling p (r/4) (t i) m (D i) ∧
      Pairwise (Disjoint on D i) ∧ (⋃ j, D i j) = X.position ⁻¹' closedBall p (t i) ∧
      (∑ j, X.partVarifold (D i j)) =
        X.varifold.restrict (Prod.fst ⁻¹' closedBall p (t i)) ∧
      ∀ j, D i j = U (φ i) (e j) ∩ X.position ⁻¹' closedBall p (t i) ∧
        IsClosedEmbedding ((D i j).domRestrict X.position) ∧
        Nonempty (↥(D i j) ≃ₜ ↥(closedBall (0:ℂ) 2)) ∧
        Nonempty (↥(X.position '' D i j) ≃ₜ ↥(closedBall (0:ℂ) 2)) ∧
        ∀ z ∈ closedBall p (t i), ∀ b ∈ Ioc (0:ℝ) (t i),
          X.area.real (D i j ∩ X.position ⁻¹' ball z b) < Real.pi*(1+η)*b^2) ∧
    (∀ j, VagueMeasureTendsto (fun i ↦ (S (φ i)).partVarifold (D i j)) atTop (V j)) ∧
    ∀ j, VagueMeasureTendsto (fun i ↦
      (μHE[2] : Measure E).restrict ((S (φ i)).position '' D i j))
      atTop (surfaceVarifoldMass (V j))

private theorem frequent_equiv [Finite J] {P : ℕ → (Fin m ≃ J) → Prop}
    (h : ∀ᶠ n in atTop, ∃ e, P n e) :
    ∃ e, ∃ᶠ n in atTop, P n e := by
  by_contra! hn
  obtain ⟨i,⟨e,he⟩,ha⟩ := (h.and (eventually_all.mpr hn)).exists
  exact ha e he

/-- Reindexing preserves all individual marked and Hausdorff limits. -/
public theorem HasEmbeddedComponentSequence.realize [Finite J]
    (h : HasEmbeddedComponentSequence S p (r/4) s η V) {U : ℕ → J → Set M}
    (hsm : ∀ n, ContMDiff IP 𝓘(ℝ, E) ∞ (S n).position)
    (hmatch : ∀ᶠ n in atTop,
      ∀ a, (S n).IsCoveringMaterialCut p (r/4) a m →
        let K := (S n).position ⁻¹' closedBall p a
        ∃ e : ConnectedComponents K ≃ J, ∀ c, materialComponent c = U n (e c) ∩ K) :
    HasRealizedComponentLabels S p r s η V U := by
  obtain ⟨φ,t,D,hφ,ht,hl,hv,hμ⟩ := h.complete_labels
  have hall : ∀ᶠ n in atTop, ∃ e : Fin m ≃ J, ∀ j, D n j =
      U (φ n) (e j) ∩ (S (φ n)).position ⁻¹' closedBall p (t n) := by
    filter_upwards [hφ.tendsto_atTop.eventually hmatch] with n hn
    obtain ⟨hc,e,he⟩ := (hl n).2.1
    obtain ⟨b,hb⟩ := hn (t n) hc
    exact ⟨e.trans b,fun j ↦ (he j).trans (hb (e j))⟩
  obtain ⟨e,he⟩ := frequent_equiv hall
  obtain ⟨ψ,hψ,hψ'⟩ := extraction_of_frequently_atTop he
  refine ⟨e,φ ∘ ψ,t ∘ ψ,D ∘ ψ,hφ.comp hψ,ht.comp hψ.tendsto_atTop,?_,
    fun j ↦ (hv j).comp hψ.tendsto_atTop, fun j ↦ (hμ j).comp hψ.tendsto_atTop⟩
  intro i
  obtain ⟨hu,hc,hd,hcov,hs,hemb⟩ := hl (ψ i)
  refine ⟨hu,hc,hd,hcov,hs,?_⟩
  intro j
  obtain ⟨hD,hI⟩ := hc.closed_disks (hsm _) j (hemb j).1
  exact ⟨hψ' i j,(hemb j).1,hD,hI,(hemb j).2⟩

end LeanGeometry.Ilmanen1995
