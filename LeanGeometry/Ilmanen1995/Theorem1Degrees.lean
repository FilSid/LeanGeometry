module

public import LeanGeometry.Ilmanen1995.Theorem1MaterialCuts
public import LeanGeometry.Ilmanen1995.AnnularDensityTransfer

/-! # Branch degrees on the same transverse cuts in Theorem 1

Count the filled material fibre with its chart degrees at each exceptional
point. Retain the full annular decompositions at all active radii.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) (hT : 0 < T)
    (k : ℕ → ℝ) (hp : ∀ n, 0 < k n) (hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s))

include hImm hProper hFlow hD hSix hfin hT hp hz hν

/-- The same parametrization and the same exhaustion give both
the global genus bound and the exact pointwise multiplicities. -/
public theorem theorem1_material_cuts_with_degrees :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ (∀ n, 0 < k (j n)) ∧ Tendsto (k ∘ j) atTop (𝓝 0) ∧
      Tendsto t atTop (𝓝 (-1)) ∧ (∀ n, t n ≤ -1 ∧ T + k (j n) ^ 2 * t n ∈ Ioo 0 T) ∧
      (∀ s < 0, (ν s).Regular ∧
        VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k (j n))
          (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)) ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      (∀ q ∈ Q, (f ⁻¹' {q}).Finite ∧ ∃ d : ↥(f ⁻¹' {q}) → ℕ,
        (∀ x, HasChartIndex f x.val (d x)) ∧
        Tendsto (fun s ↦ (ν (-1)).real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
          (𝓝 ((∑ᶠ x, d x : ℕ) : ℝ))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularDegreesAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) := by
  intro G
  obtain ⟨j,t,Q,θ,X,top,ch,f,hj,hp',hz',ht,hs,hv,hclosed,hdisc,hsub,hnum,hc,hg,hmeasure,
      cap,R,r,K,hcap,hseq,hm,hex⟩ :=
    theorem1_material_immersion_cuts F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  have hnull (q : E) : ν (-1) {q} = 0 := by
    rw [hmeasure (-1) (by norm_num)]
    apply withDensity_absolutelyContinuous
    have := Measure.nullSingletonClass_hausdorff E
      (show (0:ℝ) < ((2:ℕ) : ℝ) by norm_num)
    rw [Measure.euclideanHausdorffMeasure_def,smul_apply,measure_singleton,smul_zero]
  have hd (n : ℕ) (q : E) (hq : q ∈ Q)
      (ha : (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty)
      (ρ : ℝ) (hρ : ρ ∈ Ioc 0 (r n q)) : HasAnnularDegreesAt (ν (-1)) f q ρ :=
    hc.parametrization.annular_indices_of_mass hq hρ.1 (hnull q) (hm n q hq ha ρ hρ)
  refine ⟨j,t,Q,θ,X,top,ch,f,hj,hp',hz',ht,hs,hv,hclosed,hdisc,hsub,hnum,hc,hg,hmeasure,
    ?_,cap,R,r,K,hcap,hseq,hd,hex⟩
  intro q hq
  obtain ⟨n,hn⟩ := (hseq.outer_tendsto.eventually (eventually_ge_atTop (dist q 0))).exists
  have hr := (hseq.inner q hq).1 n
  exact (hd n q hq ⟨q,mem_closedBall_self hr.le,mem_closedBall.mpr hn⟩ _
    ⟨hr,le_rfl⟩).fiber_density

end LeanGeometry.Ilmanen1995
