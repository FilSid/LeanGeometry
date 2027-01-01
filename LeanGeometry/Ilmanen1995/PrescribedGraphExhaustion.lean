module

public import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
public import LeanGeometry.Ilmanen1995.PrescribedEndComparison
import LeanGeometry.Ilmanen1995.BlowupAtlasDiagonalization
import LeanGeometry.Ilmanen1995.SlicewiseArea
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! # Theorem 1 with assigned material exceptions on the graph selection

Ilmanen (1995), pp. 23–25. Fix the material slices, chart atlas, labels
and filling first. A family of connected sets on those slices can then be
specified with vanishing total extrinsic diameter. The subsequence
incorporates each active piece into the actual projection used on the
interior. Equation (23) uses the same atlas, ambient measures and slices.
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

/-- The family may vary after the initial selection. There is no uniform
bound on its cardinality. The actual labels are transported by one fixed
change of material coordinates. All identifications below use the same
subsequence and the same regular inclusion into the filling. -/
public theorem theorem1_exhaustion_with_prescribed_disks :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ σ₀ ∈ Ioo (0 : ℝ) 1, ∃ K₀ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∃ (σ : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E)
        (S : ℕ → ProperImmersedSurfaceSlice M E) (W : Measure (SurfaceVarifoldPoint E)) (Λ : Measure E)
        (M₀ : Type) (_ : TopologicalSpace M₀) (_ : T2Space M₀)
        (_ : SecondCountableTopology M₀) (_ : ChartedSpace Plane M₀)
        (_ : IsManifold IP ∞ M₀) (_ : MeasurableSpace M₀) (_ : BorelSpace M₀)
        (_ : Nonempty M₀) (u : Diffeomorph IP IP M₀ M ∞)
        (L : UnconditionalShrinkerAtlasData M₀ E (fun n ↦ (S n).pullback u) W ν θ Q),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ parabolicMaterialPosition y T (k (σ n)) F (t n, x)
      StrictMono σ ∧ Tendsto t atTop (𝓝 (-1)) ∧
      (∀ n, t n ≤ -1 ∧ T + k (σ n) ^ 2 * t n ∈ Ioo 0 T) ∧
      L.diag = id ∧ (∀ n, (S n).position = H n) ∧
      Λ.Regular ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) t S W (ν (-1)) Λ
        (gaussianBallGrowthConstant * D)
        (fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * (gaussianBallGrowthConstant * D)) +
          (18 * (gaussianBallGrowthConstant * D)) * R ^ 2) ∧
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q (branchedConcentrationThreshold D)
        (fun R ↦ (4 * Real.pi * (G : ℝ) + 96 * (gaussianBallGrowthConstant * D)) +
          (18 * (gaussianBallGrowthConstant * D)) * R ^ 2) ∧
      HasSelectedGraphWindows S W Λ (ν (-1)) Q θ f L.atlas D σ₀ K₀ ε₀ ∧
      ∃ (W' : Opens X) (b : Diffeomorph IP IP L.atlas.manifold W' ∞),
        (W' : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = L.atlas.immersion z) ∧
      ∀ {γ : ℕ → Type} [∀ n, Fintype (γ n)] (B : ∀ n, γ n → Set M),
        (∀ᶠ n in atTop, ∀ i, IsPreconnected (B n i) ∧ Bornology.IsBounded (H n '' B n i)) →
        Tendsto (fun n ↦ ∑ i, Metric.diam (H n '' B n i)) atTop (𝓝 0) →
      ∃ j : ℕ → ℕ, StrictMono j ∧
      HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G (k ∘ (σ ∘ j)) (t ∘ j) ν ∧
      IsClosed Q ∧ IsDiscrete Q ∧ Q ⊆ (ν (-1)).support ∧
      (∀ R > 0, (Q ∩ ball 0 R).Finite ∧ ((Q ∩ ball 0 R).ncard : ℝ) ≤
        branchedConcentrationCountConstant D * (R ^ 2 + 1 + 16 * Real.pi * ((G : ℝ) / 2))) ∧
      HasBranchedShrinkerCuts ν Q θ G (H ∘ j) f ∧
      materialTwiceCappedGenus ∞ (univ : Set X) ≤ materialTwiceCappedGenus ∞ (univ : Set M) ∧
      (∀ s < 0, ν s = (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞))) ∧
      ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap (H ∘ j) f R r K ∧
        (∀ n, ∀ q ∈ Q, (closedBall q (r n q) ∩ closedBall 0 (R n)).Nonempty →
          ∀ ρ ∈ Ioc 0 (r n q), HasAnnularMassAt (ν (-1)) f q ρ) ∧
        ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
          (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
          IsMaterialImmersionExhaustion ν Q θ (H ∘ j) f R r K Y V e i ∧
          HasGraphDiskSelection F (smoothFlowArea F hF) y T D G (k ∘ (σ ∘ j)) (t ∘ j)
            ν Q θ f L.atlas ∧
          HasSelectedGraphWindows (S ∘ j) W Λ (ν (-1)) Q θ f L.atlas D σ₀ K₀ ε₀ ∧
          (∀ n,
            let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
            let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
            HasSmallProjectedCut L.atlas (H (j n)) C O (1 / R n) ∧
            IsSmallProjectedRestriction L.atlas (H (j n)) C O (fun z ↦ (b z).val) (Y n)
              (fun x ↦ (e n x).val) (1 / R n) ∧
            ∃ (K₃ : Set L.atlas.manifold) (S₀ : L.atlas.ProjectionStarCover K₃)
                (l : ℕ) (W₀ : Fin l → Set L.atlas.manifold) (lab : Fin l → L.atlas.ι) (ξ : ℝ),
              IsCompact K₃ ∧ (∀ i, IsOpen (W₀ i)) ∧ K₃ ⊆ ⋃ i, W₀ i ∧
              (∀ i, W₀ i ⊆ range (L.atlas.ιMap (lab i))) ∧ ξ ∈ Ioc 0 (1 / R n) ∧
              let A := fun i ↦ u '' L.compSet (lab i) (j n)
              HasPrescribedProjectedCut S₀ (H (j n)) C O (1 / R n) ξ W₀ A (B (j n)) ∧
              IsPrescribedProjectedRestriction S₀ (H (j n)) C O (fun z ↦ (b z).val) (Y n)
                (fun x ↦ (e n x).val) (1 / R n) ξ W₀ A (B (j n))) ∧
          (∀ n, ∀ x : Y n, dist (H (j n) x.val) (f (e n x).val) < 2 * (1 / R n)) ∧
          (∀ η > 0, ∀ᶠ m in atTop, ∀ n (h : n ≤ m) (x : Y n),
            dist (H (j m) (i n m h x).val) (f (e n x).val) < η) ∧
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
  obtain ⟨W, A, θ, τ, P, d, hd, h, Λ, σ, t, S, hΛ, hσ, hsel⟩ :=
    exists_integral_slices_of_slicewise_convergent_zoom F hF hImm hProper hFlow y hD hInitial
      hg.ge hT k hp hz hν
  have hC : 0 ≤ gaussianBallGrowthConstant * D := by
    unfold gaussianBallGrowthConstant
    positivity
  let _ : W.Regular := h.2.1
  obtain ⟨M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, u, _, _⟩ :=
    exists_type0_smooth_surface_equiv M
  have hsel₀ := HasGaussianBlowupSelection.pullback u hsel h.2.2.2.1 hC
  have hG₀ := materialTwiceCappedGenus_le_of_diffeomorph_univ u hg.ge
  obtain ⟨Q, hQ, L, _, hnested⟩ := h.exists_atlas_with_nested_cuts hsel₀ hd.2
  have hε := branchedConcentrationThreshold_pos D
  obtain ⟨Q', hQ', _⟩ := hsel.2.2.2.2 _ hε
  have heq : Q' = Q := hQ'.1.trans hQ.1.symm
  subst Q'
  let _ : ChartedSpace ℂ L.atlas.manifold := atlasChartedSpaceComplex L.atlas
  have hplane : chartedSpacePlaneOfComplex L.atlas.manifold =
      (inferInstance : ChartedSpace Plane L.atlas.manifold) :=
    chartedSpacePlaneOfComplex_chartedSpaceComplexOfPlane _ _
  obtain ⟨X, tX, cX, f, hf, hg, hmult, hends, hincl, hbridge⟩ :=
    exists_branchedShrinkerParametrization_with_inclusion h hsel₀ hQ hε L hG₀
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  have _ : IsManifold IP ∞ X := hf.isManifold_plane
  have _ : SecondCountableTopology X := hf.secondCountable
  have hbridge' (U : Set E) (ho : IsOpen U) (hu : U ⊆ Qᶜ) :
      OpenPartsDiffeomorphic (L.atlas.immersion ⁻¹' U) (f ⁻¹' U) := by
    have hb := hbridge U ho hu
    rw [hplane] at hb
    exact hb
  rw [hplane] at hincl
  obtain ⟨V₀, i, hV, hi⟩ := hincl
  choose! bound hbound hmass using hends
  have hbase := hsel.comp_strictMono L.strictMono_diag
  obtain ⟨σ₀, hσ₀, K₀, hK₀, e₀, he₀, hu⟩ := exists_selected_graph_windows D
  have hQbase := hQ'.comp_strictMono L.strictMono_diag
  refine ⟨σ₀, hσ₀, K₀, hK₀, e₀, he₀, σ ∘ L.diag, t ∘ L.diag,
    Q, θ, X, tX, cX, f, S ∘ L.diag, W, Λ,
    M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, u, L.onProjectedSequence strictMono_id, ?_⟩
  intro H
  have hpos (n : ℕ) : (S (L.diag n)).position = H n := (hbase.1.2.2.2.1 n).2.2.1
  refine ⟨hσ.comp L.strictMono_diag, hbase.1.2.2.1,
    fun n ↦ ⟨(hbase.2.2.1 n).1.2, (hbase.1.2.2.2.1 n).2.1⟩, rfl, hpos,
    hΛ, hbase, hQbase, hu i.toEquiv h hbase hd.2 hQbase hf.range_eq hmult hV hi,
    V₀, i, hV, hi, ?_⟩
  intro γ _ B hE hdiam
  have hsm (n : ℕ) : ContMDiff IP 𝓘(ℝ, E) ∞ (H n) := by
    rw [← hpos]
    exact (hbase.1.2.2.2.1 n).2.2.2.2.1
  have hpr (n : ℕ) : IsProperMap (H n) := (hpos n) ▸ (S (L.diag n)).proper
  obtain ⟨j, hj, cap, R, r, K, hcap, hseq, hsmall, hproj, hcomp⟩ :=
    L.exists_prescribed_projected_cuts_below (X := H) h hsel₀ hQ hd.2 ⟨hε, le_rfl⟩ hnested
      u (fun n ↦ congrArg (fun g ↦ g ∘ u) (hpos n)) hsm hpr hf.smooth_plane hbridge'
      bound hbound B hE hdiam
  have hmono := L.strictMono_diag.comp hj
  have hs := hsel.comp_strictMono hmono
  have hQj := hQ'.comp_strictMono hmono
  have hcuts : HasBranchedShrinkerCuts ν Q θ G (H ∘ j) f :=
    ⟨hf, hg, hmult, cap, R, r, K, hcap, hseq, fun n ↦ ((hcomp n).1.trans (hcomp n).2).symm⟩
  have hcount := fun R hR ↦ hQ'.ncard_ball_le_branchedConcentrationCountConstant hC
    (by rw [max_eq_left hD]) (R := R) hR
  have hflow : HasBranchedShrinkerFlow F (smoothFlowArea F hF) y T D G
      (k ∘ ((σ ∘ L.diag) ∘ j)) ((t ∘ L.diag) ∘ j) ν :=
    ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1, fun n ↦ ⟨(hs.2.2.1 n).1.2, (hs.1.2.2.2.1 n).2.1⟩,
      fun s hneg ↦ ⟨(hν s hneg).1, (hν s hneg).2.comp (hσ.comp hmono).tendsto_atTop⟩,
      Q, θ, X, tX, cX, f, hQj.2.2.2.1, hQj.2.2.2.2.1, hQj.2.2.1, hcount, hcuts,
      W, A, τ, P, d, Λ, S ∘ (L.diag ∘ j), hd, h, hΛ, hs, hQj⟩
  have hdisks : HasGraphDiskSelection F (smoothFlowArea F hF) y T D G
      (k ∘ ((σ ∘ L.diag) ∘ j)) ((t ∘ L.diag) ∘ j) ν Q θ f L.atlas :=
    ⟨W, A, τ, P, d, Λ, S ∘ (L.diag ∘ j), hd, h, hΛ, hs, hQj,
      ⟨M₀, t₀, hT₂, hSC, c₀, hM₀, m₀, hB₀, hn₀, u, L.onProjectedSequence hj, rfl, rfl⟩,
      σ₀, hσ₀, K₀, hK₀, e₀, he₀, hu i.toEquiv h hs hd.2 hQj hf.range_eq hmult hV hi⟩
  let O (n : ℕ) := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
  let Y (n : ℕ) : Opens M := ⟨(K n).carrier \ (K n).ambientBoundary, (hcomp n).1.choose⟩
  let V (n : ℕ) : Opens X := ⟨f ⁻¹' O n, (hcomp n).1.choose_spec.choose⟩
  obtain ⟨_, _, havoid, _⟩ := hseq.ambient_window_exhaustion
  have hv (n : ℕ) : V n ≤ V₀ := by
    change f ⁻¹' O n ⊆ (V₀ : Set X)
    rw [hV]
    exact preimage_mono (havoid n)
  choose K₃ S₀ l W₀ lab ξ hK₃ ho hc hl hξ hp₀ using hproj
  choose e he' using fun n ↦ (hp₀ n).exists_restriction (Y := Y n) (hξ n).2 i hi
    (hseq.open_part n) rfl (hv n)
  have he'' := fun n ↦ (he' n).labeled.small (hξ n).2
  obtain ⟨a, he⟩ := hseq.exists_inclusions_of_diffeomorphisms hcuts e
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun n ↦ ((hcomp n).1.trans (hcomp n).2).symm)
  have hdist (n : ℕ) (x : Y n) : dist (H (j n) x.val) (f (e n x).val) < 2 * (1 / R n) := by
    refine (he'' n).dist_lt (f := f) hi ?_ x
    rw [show (Y n : Set M) = _ from hseq.open_part n]
    exact preimage_mono (hp₀ n).2.1
  refine ⟨j, hj, hflow, hQj.2.2.2.1, hQj.2.2.2.2.1, hQj.2.2.1, fun v hv ↦
    ⟨((hQj.2.2.2.2.2.1 v hv.le).1).subset (inter_subset_inter_right _ ball_subset_closedBall),
      hcount v hv⟩, hcuts, hcuts.genus.trans ?_, fun _ hs ↦
    hcuts.measure_eq_withDensity_card_fiber h hQj.2.2.2.2.1 hs,
    cap, R, r, K, hcap, hseq,
    fun n q hq ha ρ hρ ↦ hmass q hq ρ ⟨hρ.1, hρ.2.trans (hsmall n q hq ha).le⟩,
    Y, V, e, a, he, hdisks, hu i.toEquiv h hs hd.2 hQj hf.range_eq hmult hV hi,
    fun n ↦ ⟨(hp₀ n).labeled.small (hξ n).2, he'' n,
      K₃ n, S₀ n, l n, W₀ n, lab n, ξ n, hK₃ n, ho n, hc n, hl n, hξ n, hp₀ n, he' n⟩,
    hdist, ?_, ?_⟩
  · exact (ENat.natCast_toNat hfin).le
  · intro η hη
    have hlim : Tendsto (fun m ↦ (2 : ℝ) * (1 / R m)) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero.comp hseq.outer_tendsto).const_mul (2 : ℝ)
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with m hm n hnm x
    rw [← he.compatible n m hnm x]
    exact (hdist m _).trans hm
  intro n
  rw [(he.domains n).1]
  exact hseq.exists_frontier_chart (fun n ↦ hsm (j n)) n

end LeanGeometry.Ilmanen1995
