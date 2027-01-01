module

public import LeanGeometry.Ilmanen1995.GraphDiskSelection
public import LeanGeometry.Ilmanen1995.ProjectionRestriction
public import LeanGeometry.Ilmanen1995.MaterialExhaustion
public import LeanGeometry.Ilmanen1995.MaterialFrontierChart
public import LeanGeometry.Ilmanen1995.BranchedShrinkerMass
import LeanGeometry.Ilmanen1995.SlicewiseArea

/-! # Theorem 1 with (23) and the comparison immersions on one selection

Ilmanen (1995), pp. 20–21 and 24–25. Start with the area in (6) counted
on the immersion and the actual finite capped genus. Keep the prescribed
zoom and limit, the positive holes on both surfaces, the boundary charts
and the isometric inclusions for the comparison metrics on a single sequence.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

universe uE

variable {M : Type*} {E : Type uE} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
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

/-- Theorem 1(i)–(iii), including the identification of the negative-time
measures and the intermediate exhaustion on p. 25. Each `Y n` is the full
open preimage in the original material, with a half-plane chart at every
frontier point. The normalized density at time `-1` is the multiplicity `θ`
away from `Q`. Over every hole meeting the outer ball the same filling
has an annular decomposition with its actual measures, down to every
smaller radius. The identification on every interior is the endpoint of the
two projection homotopies under one fixed inclusion of the atlas.
On every cut the error is below twice the reciprocal outer radius. This
gives uniform convergence on all earlier interiors at once, transported
by the very same isometric inclusions. The chosen atlas, concentration
set and material sequence also carry the uniform graph disks of (23),
with their exact fiber multiplicities and curvature bounds. -/
public theorem theorem1_material_immersion_exhaustion_with_graph_disks :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          (∃ (A : EmbeddedShrinkerChartAtlas E) (W : Opens X)
              (b : Diffeomorph IP IP A.manifold W ∞),
            (W : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
            HasGraphDiskSelection F (smoothFlowArea F hF) y T D G (k ∘ j) t ν Q θ f A ∧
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
  intro G
  have ht : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hArea := (smoothFlowArea_eq_lintegral_fiber_card F hF ht (hImm 0 ht) (hProper 0 ht)).2.2
  have hInitial (z : E) (q : ℝ) (hq : 0 < q) :
      smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' ball z q) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2) :=
    (hArea _ isOpen_ball.measurableSet).trans_le (hSix z q hq)
  have hg : (G : ℕ∞) = materialTwiceCappedGenus ∞ (univ : Set M) := ENat.natCast_toNat hfin
  obtain ⟨j, t, hj, hflow, Q, θ, X, tX, cX, f, hc, hd, hsub, hcount, hf,
      W, A, τ, P, d, Λ, S, hdD, h, hreg, hsel, hQ, hmatch⟩ :=
    theorem1_convergent_zoom_selected_projected_cuts F hF hImm hProper hFlow y hD hInitial
      hg.ge hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨cap, R, r, K, hcap, hseq, hends, ⟨A', W', b, hw, hb, hchosen⟩, hcomp⟩ := hmatch
  have hproj := fun n ↦ (hchosen n).2
  let _ : Λ.Regular := hreg
  obtain ⟨σ,hσ,K₀,hK₀,e₀,he₀,hu⟩ := exists_selected_graph_windows D
  have hdisks : HasGraphDiskSelection F (smoothFlowArea F hF) y T D G (k ∘ j) t ν Q θ f A' :=
    ⟨W, A, τ, P, d, Λ, S, hdD, h, hreg, hsel, hQ, (hchosen 0).1, σ, hσ, K₀, hK₀, e₀, he₀,
      hu b.toEquiv h hsel hdD.2 hQ hf.parametrization.range_eq hf.multiplicity hw hb⟩
  let O (n : ℕ) := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
  let Y (n : ℕ) : Opens M := ⟨(K n).carrier \ (K n).ambientBoundary, (hcomp n).1.choose⟩
  let V (n : ℕ) : Opens X := ⟨f ⁻¹' O n, (hcomp n).1.choose_spec.choose⟩
  obtain ⟨_, _, havoid, _⟩ := hseq.ambient_window_exhaustion
  have hv (n : ℕ) : V n ≤ W' := by
    change f ⁻¹' O n ⊆ (W' : Set X)
    rw [hw]
    exact preimage_mono (havoid n)
  choose e he' using fun n ↦ (hproj n).exists_restriction (Y := Y n) b hb
    (hseq.open_part n) rfl (hv n)
  obtain ⟨i, he⟩ := hseq.exists_inclusions_of_diffeomorphisms hf e
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun n ↦ ((hcomp n).1.trans (hcomp n).2).symm)
  have hdist (n : ℕ) (x : Y n) :
      dist (parabolicMaterialPosition y T ((k ∘ j) n) F (t n, x.val)) (f (e n x).val) <
        2 * (1 / R n) := by
    refine (he' n).dist_lt (f := f) hb ?_ x
    rw [show (Y n : Set M) = _ from hseq.open_part n]
    exact preimage_mono (hproj n).projected.2.1
  refine ⟨j, t, Q, θ, X, tX, cX, f, hj, hflow, hc, hd, hsub, fun u hu ↦
    ⟨((hQ.2.2.2.2.2.1 u hu.le).1).subset (inter_subset_inter_right _ ball_subset_closedBall),
      hcount u hu⟩, hf, hf.genus.trans hg.le, fun _ hs ↦ hf.measure_eq_withDensity_card_fiber h hd hs,
    cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he,
    ⟨A', W', b, hw, hb, hdisks, fun n ↦ ⟨hproj n, he' n⟩⟩, hdist, ?_, ?_⟩
  · intro η hη
    have hlim : Tendsto (fun m ↦ (2 : ℝ) * (1 / R m)) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero.comp hseq.outer_tendsto).const_mul (2 : ℝ)
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with m hm n hnm x
    rw [← he.compatible n m hnm x]
    exact (hdist m _).trans hm
  have hH (n : ℕ) : ContMDiff IP 𝓘(ℝ, E) ∞
      (fun x ↦ parabolicMaterialPosition y T ((k ∘ j) n) F (t n, x)) := by
    obtain ⟨_, _, hpos, _, hsm, _⟩ := hsel.1.2.2.2.1 n
    rwa [← hpos]
  intro n
  rw [(he.domains n).1]
  exact hseq.exists_frontier_chart hH n

/-- Theorem 1(i)–(iii), including the identification of the negative-time
measures and the intermediate exhaustion on p. 25. Each `Y n` is the full
open preimage in the original material, with a half-plane chart at every
frontier point. The normalized density at time `-1` is the multiplicity `θ`
away from `Q`. Over every hole meeting the outer ball the same filling
has an annular decomposition with its actual measures, down to every
smaller radius. The identification on every interior is the endpoint of the
two projection homotopies under one fixed inclusion of the atlas.
On every cut the error is below twice the reciprocal outer radius. This
gives uniform convergence on all earlier interiors at once, transported
by the very same isometric inclusions. -/
public theorem theorem1_material_immersion_exhaustion_with_small_projections :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          (∃ (A : EmbeddedShrinkerChartAtlas E) (W : Opens X)
              (b : Diffeomorph IP IP A.manifold W ∞),
            (W : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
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
  intro G
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
      cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he, ⟨A, W, b, hw, hb, _, hproj⟩, hrest⟩ :=
    theorem1_material_immersion_exhaustion_with_graph_disks F hF hImm hProper hFlow y
      hD hSix hfin hT k hp hz hν
  exact ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
    cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he, ⟨A, W, b, hw, hb, hproj⟩, hrest⟩

/-- Retain the two projection homotopies while forgetting the displacement bounds. -/
public theorem theorem1_material_immersion_exhaustion_with_projections :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
          (∃ (A : EmbeddedShrinkerChartAtlas E) (W : Opens X)
              (b : Diffeomorph IP IP A.manifold W ∞),
            (W : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
            ∀ n, let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
              let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
              HasProjectedCut A (H n) C O ∧
              IsProjectedRestriction A (H n) C O (fun z ↦ (b z).val) (Y n)
                (fun x ↦ (e n x).val)) ∧
          ∀ n, ∀ p ∈ frontier (Y n : Set M), ∃ a : OpenPartialHomeomorph M Plane,
            p ∈ a.source ∧ a p = 0 ∧ ContMDiffOn IP IP ∞ a a.source ∧
            ContMDiffOn IP IP ∞ a.symm a.target ∧
            ∀ x ∈ a.source, (x ∈ (Y n : Set M) ↔ 0 < (a x).1) ∧
              (x ∈ closure (Y n : Set M) ↔ 0 ≤ (a x).1) ∧
              (x ∈ frontier (Y n : Set M) ↔ (a x).1 = 0) := by
  intro G
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
      cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he, ⟨A, W, b, hw, hb, hproj⟩, _, _, hrest⟩ :=
    theorem1_material_immersion_exhaustion_with_small_projections F hF hImm hProper hFlow y
      hD hSix hfin hT k hp hz hν
  exact ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
    cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he,
    ⟨A, W, b, hw, hb, fun n ↦ ⟨(hproj n).1.projected, (hproj n).2.restriction⟩⟩, hrest⟩

/-- The joint exhaustion and annular measures with the projection data forgotten. -/
public theorem theorem1_material_immersion_exhaustion_with_ends :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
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
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
      cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he, _, hrest⟩ :=
    theorem1_material_immersion_exhaustion_with_projections F hF hImm hProper hFlow y
      hD hSix hfin hT k hp hz hν
  exact ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
    cap, R, r, K, hcap, hseq, hends, Y, V, e, i, he, hrest⟩

/-- Theorem 1(i)–(iii), including the identification of the negative-time
measures and the intermediate exhaustion on p. 25. Each `Y n` is the full
open preimage in the original material, with a half-plane chart at every
frontier point. The normalized density at time `-1` is the multiplicity `θ`
away from `Q`. -/
public theorem theorem1_material_immersion_exhaustion :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ j) t ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G H f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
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
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
      cap, R, r, K, hcap, hseq, _, hrest⟩ :=
    theorem1_material_immersion_exhaustion_with_ends F hF hImm hProper hFlow y hD hSix hfin hT k hp hz hν
  exact ⟨j, t, Q, θ, X, tX, cX, f, hj, hf, hQ, hd, hs, hn, hc, hg, hm,
    cap, R, r, K, hcap, hseq, hrest⟩

end LeanGeometry.Ilmanen1995
