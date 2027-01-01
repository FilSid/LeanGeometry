module

public import LeanGeometry.Ilmanen1995.QuantitativeSelection

/-! # Theorem 1 with a common quantitative atlas, filling and exhaustion

The constants precede the material surface, the ambient space, the flow,
the prescribed dilation sequence, and its weak limit. All degrees and
regular and punctured disk estimates are for the same parametrization.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE uM

set_option maxHeartbeats 1400000 in
/-- On a nonempty material surface, a single selection for (i)–(iii),
(22)–(23), both alternatives of Lemma 12, and the transverse cuts
with their actual annular degrees. -/
public theorem theorem1_quantitative_exhaustion {D : ℝ} (hD : 0 ≤ D) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ D' ≥ D,
    branchedConcentrationThreshold D' ∈ Ioc 0 (windowTolerance D) ∧
    ∀ {M : Type uM} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (_hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (_hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (_hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (y : E)
    (_hSix : ∀ z : E, ∀ q > 0,
      (∫⁻ w in ball z q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {w}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (_hfin : materialTwiceCappedGenus ∞ (univ : Set M) ≠ ⊤) (_hT : 0 < T)
    (k : ℕ → ℝ) (_hp : ∀ n, 0 < k n) (_hz : Tendsto k atTop (𝓝 0))
    {ν : ℝ → Measure E}
    (_hν : ∀ s < 0, (ν s).Regular ∧
      VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale y T (k n)
        (fun u ↦ (smoothFlowArea F hF u).map (fun x ↦ F (u, x))) s) atTop (ν s)),
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D' G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D' * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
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
          (∃ (A : EmbeddedShrinkerChartAtlas E) (W : Opens X)
              (b : Diffeomorph IP IP A.manifold W ∞),
            (W : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
            HasGraphDiskSelection F (smoothFlowArea F hF) y T D' G (k ∘ j) t ν Q θ f A ∧
            HasQuantitativeSelection F (smoothFlowArea F hF) y T D D' C₁ C₂ G (k ∘ j) t
              ν Q θ f A (fun z ↦ (b z).val) ∧
            ∀ n, let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
              let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
              HasSmallProjectedCut A (H n) C O (1 / R n) ∧
              IsSmallProjectedRestriction A (H n) C O (fun z ↦ (b z).val) (Y n)
                (fun x ↦ (e n x).val) (1 / R n)) ∧
          (∀ n, ∀ x : Y n, dist (H n x.val) (f (e n x).val) < 2 * (1 / R n)) ∧
          (∀ η > 0, ∀ᶠ m in atTop, ∀ n (h : n ≤ m) (x : Y n),
            dist (H m (i n m h x).val) (f (e n x).val) < η) ∧
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) := by
  obtain ⟨C₁,hC₁,C₂,hC₂,δ,_,htol,hquant⟩ := exists_quantitative_threshold.{uE,uM} hD
  let L := thresholdParameter D δ
  have hL : D ≤ L := le_max_left ..
  refine ⟨C₁,hC₁,C₂,hC₂,L,hL,htol,?_⟩
  intro M E _ _ _ _ _ _ _ _ _ _ _ _ _ F T hF hImm hProper hFlow y hSix hfin hT k hp hz ν hν G
  obtain ⟨j,t,Q,θ,X,top,ch,f,hj,hflow,hclosed,hdisc,hsub,hnum,hc,hg,hmeasure,
      cap,R,r,K,hcap,hseq,hm,Y,V,e,i,hex,⟨A,U,b,hw,hb,hG,hproj⟩,hdist,hconv,hbdy⟩ :=
    theorem1_material_immersion_exhaustion_with_graph_disks F hF hImm hProper hFlow y
      (hD.trans hL) (counted_area_at_threshold_parameter F hSix δ) hfin hT k hp hz hν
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
  refine ⟨j,t,Q,θ,X,top,ch,f,hj,hflow,hclosed,hdisc,hsub,hnum,hc,hg,hmeasure,
    ?_,cap,R,r,K,hcap,hseq,hd,Y,V,e,i,hex,⟨A,U,b,hw,hb,hG,?_,hproj⟩,hdist,hconv,hbdy⟩
  · intro q hq
    obtain ⟨n,hn⟩ := (hseq.outer_tendsto.eventually (eventually_ge_atTop (dist q 0))).exists
    have hr := (hseq.inner q hq).1 n
    exact (hd n q hq ⟨q,mem_closedBall_self hr.le,mem_closedBall.mpr hn⟩ _
      ⟨hr,le_rfl⟩).fiber_density
  · refine hquant F hF hImm hProper hFlow y hSix hT b.toHomeomorph hw hb
      hc.parametrization hc.multiplicity ?_ hG
    intro q hq
    obtain ⟨n,hn⟩ := (hseq.outer_tendsto.eventually (eventually_ge_atTop (dist q 0))).exists
    have hr := (hseq.inner q hq).1 n
    exact ⟨_,hr,hm n q hq ⟨q,mem_closedBall_self hr.le,mem_closedBall.mpr hn⟩⟩

end LeanGeometry.Ilmanen1995
