module

public import LeanGeometry.Ilmanen1995.Theorem1Exhaustion
public import LeanGeometry.Ilmanen1995.FiberComponentDisks
import Mathlib.Tactic.Positivity


/-! # Closed embedded disks over a fiber of the selected atlas

A small atom at the chosen point allows the same energy tolerance at
every sufficiently small radius. The labels belong to the regular atlas
used in the cut projections, even when their images coincide.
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

/-- The selected material positions agree pointwise with the projected
maps. The inclusion, gluing, and graph estimates refer to the same atlas. -/
public theorem theorem1_material_fiber_disks :
    let G := (materialTwiceCappedGenus ∞ (univ : Set M)).toNat
    ∃ (j : ℕ → ℕ) (t : ℕ → ℝ) (Q : Set E) (θ : E → ℝ)
        (X : Type uE) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (f : X → E),
      letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
      let H := fun n x ↦ (k (j n))⁻¹ • (F (T + k (j n) ^ 2 * t n, x) - y)
      StrictMono j ∧ Tendsto t atTop (𝓝 (-1)) ∧ HasBranchedShrinkerCuts ν Q θ G H f ∧
      ∃ cap R r K, IsExcisedMaterialSequence Q cap H f R r K ∧
        ∃ (A : EmbeddedShrinkerChartAtlas E) (U : Opens X)
          (b : Diffeomorph IP IP A.manifold U ∞),
          (U : Set X) = f ⁻¹' Qᶜ ∧ (∀ z, f (b z).val = A.immersion z) ∧
          (∀ n, let C := closedBall (0 : E) (R n) \ ⋃ q ∈ Q, ball q (r n q)
            let O := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
            HasSmallProjectedCut A (H n) C O (1 / R n)) ∧
          ∃ (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E)
              (W : Measure (SurfaceVarifoldPoint E)),
            (∀ n, (S n).position = H n) ∧
            VagueMeasureTendsto (fun n ↦ (S n).curvatureEnergyMeasure) atTop Λ ∧
            Q = {p | ENNReal.ofReal (branchedConcentrationThreshold D ^ 2) ≤ Λ {p}} ∧
            ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : T2Space M₀)
              (_ : SecondCountableTopology M₀) (_ : ChartedSpace Plane M₀)
              (_ : IsManifold IP ∞ M₀) (_ : MeasurableSpace M₀) (_ : BorelSpace M₀)
              (_ : Nonempty M₀) (u : Diffeomorph IP IP M₀ M ∞)
              (L : UnconditionalShrinkerAtlasData M₀ E (fun n ↦ (S n).pullback u) W ν θ Q),
              L.atlas = A ∧ L.diag = id ∧
              ∀ p ∈ (ν (-1)).support \ Q, ∃ m : ℕ, 0 < m ∧ θ p = m ∧
                ∃ i : ↥(L.atlas.immersion ⁻¹' {p}) → L.atlas.ι,
                (∀ q, q.val ∈ range (L.atlas.ιMap (i q))) ∧
                (Pairwise fun q q' ↦ p ∉ L.atlas.O (i q) (i q')) ∧
                ∀ ε ∈ Ioc (0:ℝ) (1/10^14), Λ {p} < ENNReal.ofReal (ε^2) →
                ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s ∈ Icc (r/4) (r/2),
                  ∃ V : Fin m → Measure (SurfaceVarifoldPoint E),
                    HasRealizedComponentLabels S p r s ε V
                      (fun n q ↦ u '' L.compSet (i q) n) ∧
                    HasAtlasGraphDisks W (ν (-1)) Q θ f A p r (s/819200)
                      (((3 + 8192 * 4) * 67108864)*ε) V := by
  intro G
  obtain ⟨j, t, Q, θ, X, tX, cX, f, hj, hflow, _, _, _, _, hf, _, _,
      cap, R, r, K, _, hseq, _, _, _, _, _, _, ⟨A, U, b, hw, hb, hg, hp'⟩, _⟩ :=
    theorem1_material_immersion_exhaustion_with_graph_disks F hF hImm hProper hFlow y
      hD hSix hfin hT k hp hz hν
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  obtain ⟨S, Λ, W, hpos, hreg, hv, _, hQ,
    M₀,t₀,hT₂,hSC,c₀,hM₀,m₀,hB₀,hn₀,u,L,hA,hdiag,hcut⟩ :=
    hg.fiber_component_disks hf.parametrization.range_eq hf.multiplicity b.toEquiv hw hb
  refine ⟨j,t,Q,θ,X,tX,cX,f,hj,hflow.time_tendsto,hf,cap,R,r,K,hseq,A,U,b,hw,hb,
    fun n ↦ (hp' n).1,S,Λ,W,hpos,hv,hQ,
    M₀,t₀,hT₂,hSC,c₀,hM₀,m₀,hB₀,hn₀,u,L,hA,hdiag,?_⟩
  intro p hp
  obtain ⟨m,hm,he,i,hi,hsep,hc⟩ := hcut p hp
  refine ⟨m,hm,he,i,fun q ↦ (hi q).1,hsep,?_⟩
  intro ε hε hΛ
  let R₀ := ‖p‖ + 1
  have hR : 0 < R₀ := by unfold R₀; positivity
  let _ : Λ.Regular := hreg
  obtain ⟨U',hsub,ho,hU⟩ := ({p} : Set E).exists_isOpen_lt_of_lt _ hΛ
  have h0 : p ∈ ball 0 R₀ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_add_one _
  obtain ⟨d,hd,hb'⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter isOpen_ball).mem_nhds (show p ∈ U' ∩ ball 0 R₀ from ⟨hsub rfl,h0⟩))
  filter_upwards [hc ε hε,Ioo_mem_nhdsGT (lt_min hd (div_pos hε.1 hR))] with u hu hsmall
  obtain ⟨_,s,hs,V,hv,_,hest⟩ := hu
  have hbu := (ball_subset_ball (hsmall.2.trans_le (min_le_left ..)).le).trans hb'
  exact ⟨s,hs,V,hv,(hest ε hε R₀ hR (hsmall.2.trans_le (min_le_right ..)).le
    (hbu.trans inter_subset_right) ((measure_mono (hbu.trans inter_subset_left)).trans_lt hU)).2⟩

end LeanGeometry.Ilmanen1995
