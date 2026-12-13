module

public import LeanGeometry.Ilmanen1995.SelectedGaussProjectionCovers
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! # Splitting the material projection above a disk

Over any disk in the base remaining after removing the seam disks and
the image of the clipping sphere, the projection can be inverted on
each material sheet separately. The labels are fixed by the center
fiber. The ambient images of distinct material sheets may coincide.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ

private theorem exists_covering_sections_of_convex
    {M P : Type*} [TopologicalSpace M] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : M → P} {U : Set M} {D B : Set P}
    (hCov : IsCoveringMapOn (U.domRestrict g) B)
    (hD : IsOpen D) (hc : Convex ℝ D) (hDB : D ⊆ B) {w : P} (hw : w ∈ D)
    (hFin : (U ∩ g ⁻¹' {w}).Finite) {n : ℕ} (hn : Nat.card ↥(U ∩ g ⁻¹' {w}) = n) :
    ∃ s : Fin n → P → M,
      (∀ i, ContinuousOn (s i) D ∧ MapsTo (s i) D U ∧ ∀ v ∈ D, g (s i v) = v) ∧
      ∀ v ∈ D, ∀ x ∈ U, g x = v → ∃! i, s i v = x := by
  classical
  let : ContractibleSpace D := hc.contractibleSpace ⟨w,hw⟩
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let : Finite ↥(U ∩ g ⁻¹' {w}) := hFin
  let e : Fin n ≃ ↥(U ∩ g ⁻¹' {w}) := (Finite.equivFinOfCardEq hn).symm
  let z : D := ⟨w,hw⟩
  let ι : C(D, P) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := U.domRestrict g
  let a (i : Fin n) : U := ⟨(e i).val,(e i).property.1⟩
  have lifts (v : D) (x : U) (h : f x = ι v) :
      ∃! F : C(D, U), F v = x ∧ f ∘ F = ι :=
    hCov.existsUnique_continuousMap_lifts ι h (fun j ↦ hDB j.property)
  choose L hL using fun i ↦ (lifts z (a i) (e i).property.2).exists
  let s (i : Fin n) (v : P) := if hv : v ∈ D then (L i ⟨v,hv⟩).val else (a i).val
  have hs (i : Fin n) (v : P) (hv : v ∈ D) : s i v = (L i ⟨v,hv⟩).val :=
    dite_eq_left hv
  refine ⟨s,fun i ↦ ⟨?_,?_,?_⟩,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : D.domRestrict (s i) = Subtype.val ∘ L i :=
      funext fun v ↦ hs i _ v.property
    rw [hEq]
    exact continuous_subtype_val.comp (L i).continuous
  · intro v hv
    rw [hs i v hv]
    exact (L i ⟨v,hv⟩).property
  · intro v hv
    rw [hs i v hv]
    exact congrFun (hL i).2 ⟨v,hv⟩
  · intro v hv x hx hxv
    let u : D := ⟨v,hv⟩
    let b : U := ⟨x,hx⟩
    have hLift := lifts u b hxv
    obtain ⟨G,hG,hUnique⟩ := hLift
    let q : ↥(U ∩ g ⁻¹' {w}) := ⟨(G z).val,(G z).property,congrFun hG.2 z⟩
    let i := e.symm q
    have he : e i = q := e.apply_symm_apply _
    have hStart : G z = a i := by
      apply Subtype.ext
      change q.val = (e i).val
      rw [he]
    have hEq : L i = G :=
      (lifts z (a i) (e i).property.2).unique (hL i) ⟨hStart,hG.2⟩
    refine ⟨i,?_,?_⟩
    · change s i v = x
      rw [hs i v hv,hEq]
      exact congrArg Subtype.val hG.1
    · intro j hj
      change s j v = x at hj
      rw [hs j v hv] at hj
      have hjG : L j = G := hUnique (L j) ⟨Subtype.ext hj,(hL j).2⟩
      apply e.injective
      apply Subtype.ext
      change (a j).val = (a i).val
      rw [← (hL j).1,hjG,hStart]

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Precisely `n` separate material patches, each projecting bijectively
to `D`, with C² inverse and C² normal height. The union counts points in
the material preimage, so no ambient embeddedness is implicit. -/
@[expose] public def HasProjectionGraphs (S : ProperImmersedSurfaceSlice M E)
    (P : Submodule ℝ E) (U : Set M) (D : Set P) (n : ℕ) : Prop :=
  let g := P.orthogonalProjectionOnto ∘ S.position
  ∃ (e : Fin n → OpenPartialHomeomorph M P) (h : Fin n → P → ↥(Pᗮ)),
    (∀ i, (e i).target = D ∧ IsConnected (e i).source ∧ (e i).source ⊆ U ∧
      EqOn (e i) g (e i).source ∧
      (∀ l, ContDiffOn ℝ 2 (S.charts l ∘ (e i).symm)
        (D ∩ (e i).symm ⁻¹' (S.charts l).source)) ∧
      ContDiffOn ℝ 2 (S.position ∘ (e i).symm) D ∧ ContDiffOn ℝ 2 (h i) D ∧
      ∀ v ∈ D, S.position ((e i).symm v) = (v : E) + (h i v : E)) ∧
    Pairwise (fun i j ↦ Disjoint (e i).source (e j).source) ∧
    (⋃ i, (e i).source) = U ∩ g ⁻¹' D ∧
    ∀ v ∈ D, ∀ x ∈ U, g x = v → ∃! i, (e i).symm v = x

/-- Lifting a disk from the finite center fiber gives all of its C² sheets.
Uniqueness of lifting at the other end gives exhaustion and disjointness. -/
public theorem projectionDiskGraphs_of_cover
    (S : ProperImmersedSurfaceSlice M E) (P : Submodule ℝ E)
    {U : Set M} {B : Set P}
    (hCover : IsCoveringMapOn (U.domRestrict (P.orthogonalProjectionOnto ∘ S.position)) B)
    (hLocal : ∀ V : Set P, IsOpen V → V ⊆ B → ∀ x ∈ U,
      (P.orthogonalProjectionOnto ∘ S.position) x ∈ V → ∀ i, x ∈ (S.charts i).source →
      ∃ e : OpenPartialHomeomorph M P, x ∈ e.source ∧ e.source ⊆ U ∩ (S.charts i).source ∧
        e.target ⊆ V ∧ EqOn e (P.orthogonalProjectionOnto ∘ S.position) e.source ∧
        ContDiffOn ℝ 2 (S.charts i ∘ e.symm) e.target ∧
        ContDiffOn ℝ 2 (S.position ∘ e.symm) e.target)
    {w : P} {r : ℝ} (hr : 0 < r) (hDB : Metric.ball w r ⊆ B)
    (hFin : (U ∩ (P.orthogonalProjectionOnto ∘ S.position) ⁻¹' {w}).Finite)
    {n : ℕ} (hn : Nat.card ↥(U ∩ (P.orthogonalProjectionOnto ∘ S.position) ⁻¹' {w}) = n) :
    S.HasProjectionGraphs P U (Metric.ball w r) n := by
  let g := P.orthogonalProjectionOnto ∘ S.position
  let D := Metric.ball w r
  have hD : IsOpen D := Metric.isOpen_ball
  have hw : w ∈ D := Metric.mem_ball_self hr
  obtain ⟨s,hs,hLabel⟩ :=
    exists_covering_sections_of_convex hCover hD (convex_ball w r) hDB hw hFin hn
  have hg : Continuous g := P.orthogonalProjectionOnto.continuous.comp S.proper.continuous
  have hNear (i : Fin n) {v : P} (hv : v ∈ D) {l : ℕ} (hl : s i v ∈ (S.charts l).source) :
      (s i '' D ∈ 𝓝 (s i v)) ∧ ContDiffAt ℝ 2 (S.charts l ∘ s i) v ∧
        ContDiffAt ℝ 2 (S.position ∘ s i) v := by
    have hproj : g (s i v) = v := (hs i).2.2 v hv
    have hgv : g (s i v) ∈ D := by
      rw [hproj]
      exact hv
    obtain ⟨e,hex,_,_,heq,h₁,h₂⟩ :=
      hLocal D hD hDB (s i v) ((hs i).2.1 hv) hgv l hl
    have het : v ∈ e.target := ((heq hex).trans hproj) ▸ e.map_source hex
    have hcont := (hs i).1.continuousAt (hD.mem_nhds hv)
    have hEq : ∀ᶠ u in 𝓝 v, s i u = e.symm u := by
      filter_upwards [hD.mem_nhds hv,hcont.preimage_mem_nhds
        (e.open_source.mem_nhds hex)] with u hu hu'
      exact (e.left_inv hu').symm.trans (congrArg e.symm ((heq hu').trans ((hs i).2.2 u hu)))
    refine ⟨?_, (h₁.contDiffAt (e.open_target.mem_nhds het)).congr_of_eventuallyEq
      (hEq.mono fun u hu ↦ congrArg (S.charts l) hu),
      (h₂.contDiffAt (e.open_target.mem_nhds het)).congr_of_eventuallyEq
      (hEq.mono fun u hu ↦ congrArg S.position hu)⟩
    have ht : Tendsto g (𝓝 (s i v)) (𝓝 v) := by
      simpa only [hproj] using hg.tendsto (s i v)
    filter_upwards [e.open_source.mem_nhds hex,ht.eventually (hD.eventually_mem hv),
      ht.eventually hEq] with x hx hxD hxEq
    exact ⟨g x,hxD,hxEq.trans ((congrArg e.symm (heq hx).symm).trans (e.left_inv hx))⟩
  have hOpen (i : Fin n) : IsOpen (s i '' D) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨l,hl⟩ := S.cover (s i v)
    exact (hNear i hv hl).1
  have hC (i : Fin n) : ContDiffOn ℝ 2 (S.position ∘ s i) D := by
    intro v hv
    obtain ⟨l,hl⟩ := S.cover (s i v)
    exact (hNear i hv hl).2.2.contDiffWithinAt
  let e (i : Fin n) : OpenPartialHomeomorph M P :=
    { toFun := g
      invFun := s i
      source := s i '' D
      target := D
      map_source' := by
        rintro _ ⟨v,hv,rfl⟩
        change g (s i v) ∈ D
        rw [show g (s i v) = v from (hs i).2.2 v hv]
        exact hv
      map_target' := fun _ hv ↦ mem_image_of_mem _ hv
      left_inv' := by
        rintro _ ⟨v,hv,rfl⟩
        exact congrArg (s i) ((hs i).2.2 v hv)
      right_inv' := fun v hv ↦ (hs i).2.2 v hv
      open_source := hOpen i
      open_target := hD
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := (hs i).1 }
  let h (i : Fin n) := (Pᗮ).orthogonalProjectionOnto ∘ (S.position ∘ s i)
  have hU (i : Fin n) : (e i).source ⊆ U := (hs i).2.1.image_subset
  refine ⟨e,h,?_,?_,?_,hLabel⟩
  · intro i
    have hConn : IsConnected D := ⟨⟨w,hw⟩,(convex_ball w r).isPreconnected⟩
    refine ⟨rfl,hConn.image (s i) (hs i).1,hU i,fun _ _ ↦ rfl,?_,hC i,
      (Pᗮ).orthogonalProjectionOnto.contDiff.comp_contDiffOn (hC i),?_⟩
    · intro l v hv
      exact (hNear i hv.1 (l := l) hv.2).2.1.contDiffWithinAt
    · intro v hv
      change S.position (s i v) = (v : E) + ((Pᗮ).orthogonalProjectionOnto (S.position (s i v)) : E)
      have hv' : P.starProjection (S.position (s i v)) = (v : E) :=
        congrArg (fun p : P ↦ (p : E)) ((hs i).2.2 v hv)
      rw [Submodule.coe_orthogonalProjectionOnto_apply,Submodule.starProjection_orthogonal_val,
        hv',add_comm,sub_add_cancel]
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact hij ((hLabel (g x) ((e i).map_source hi) x (hU i hi) rfl).unique
      ((e i).left_inv hi) ((e j).left_inv hj))
  · apply Subset.antisymm
    · exact iUnion_subset fun i x hx ↦ ⟨hU i hx,(e i).map_source hx⟩
    · intro x hx
      obtain ⟨i,hi,_⟩ := hLabel (g x) hx.2 x hx.1 rfl
      exact mem_iUnion.mpr ⟨i,g x,hx.2,hi⟩

end ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On the selected slices, retain the actual Gauss cuts and the disk budget.
Every disk in the open base splits into the full number of material
graphs on its branch, with an area bound on that very disk. -/
@[expose] public def HasSelectedGaussProjectionDiskGraphs
    (S : ℕ → ProperImmersedSurfaceSlice M E) (Λ : Measure E) (Ω : ℝ)
    (x : E) (ε : ℝ≥0∞) (δ a b : ℝ) : Prop :=
    ∃ (N : ℕ) (e : Fin N → Fin 2 → E),
      (∀ i, Orthonormal ℝ (e i)) ∧
      (∀ P : SurfacePlane E, ∃ i, gaussTiltScore (e i) δ P.val < a) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℝ≥0∞, c < ε ∧ Λ (Metric.closedBall x (3*r)) < c ∧
        ∀ᶠ j in atTop, (S j).curvatureEnergyMeasure (Metric.closedBall x (3*r)) < c ∧
          ∃ (m : M) (u : ℝ), (S j).position m ∈ Metric.ball x (r/4) ∧ u ∈ Ioo 1 2 ∧
            let y := (S j).position m
            let Q := ENNReal.ofReal ((N : ℝ) *
              (32 * Real.sqrt (Ω * (2*r)^2 * c.toReal) / (b - a)))
            Metric.ball y (2*r) ⊆ Metric.closedBall x (3*r) ∧
            (S j).curvatureEnergyMeasure (Metric.ball y (2*r)) < c ∧
            ∃ (L : ∀ i, RegularMaterialScalarLevel (S j) ((S j).gaussTilt (e i) δ))
              (n : Fin N → ℕ) (K : ∀ i, Fin (n i) → Set M)
              (q : ℕ) (U : Fin q → Set M) (l : Fin q → Fin N),
              (∀ i, (L i).value ∈ Ioo a b) ∧
              (∀ i k, IsCompact (K i k) ∧ IsConnected (K i k)) ∧
              (∀ i, (⋃ k, K i k) = (S j).position ⁻¹' Metric.closedBall y (r*u) ∩
                (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ∧
              (∑ i, ∑ k, ENNReal.ofReal (Metric.diam ((S j).position '' K i k))) ≤ Q ∧
              (∀ k, IsOpen (U k) ∧ IsConnected (U k) ∧
                frontier (U k) ⊆ ((S j).position ⁻¹' Metric.sphere y (r*u)) ∪
                  ⋃ i, (S j).gaussTilt (e i) δ ⁻¹' {(L i).value}) ∧
              Pairwise (fun k k' ↦ Disjoint (U k) (U k')) ∧
              (⋃ k, U k) = (S j).position ⁻¹' Metric.ball y (r*u) ∩
                {z | ∀ i, (S j).gaussTilt (e i) δ z ≠ (L i).value} ∧
              ∀ k,
                let P := Submodule.span ℝ (range (e (l k)))
                let π := P.orthogonalProjectionOnto
                let g := π ∘ (S j).position
                (∀ z ∈ U k, (S j).gaussTilt (e (l k)) δ z < (L (l k)).value) ∧
                (∀ (ν : Measure P) [ν.IsAddHaarMeasure],
                  ν (g '' ((S j).position ⁻¹' Metric.sphere y (r*u))) = 0) ∧
                ∃ (t : Finset (Σ i, Fin (n i))) (p : (Σ i, Fin (n i)) → P)
                  (d : (Σ i, Fin (n i)) → ℝ),
                  (∀ v ∈ t, 0 ≤ d v) ∧
                  (∀ v ∈ t, ∀ w ∈ t, v ≠ w →
                    Disjoint (Metric.closedBall (p v) (d v)) (Metric.closedBall (p w) (d w))) ∧
                  (⋃ i, ⋃ v, g '' K i v) ⊆ ⋃ v ∈ t, Metric.closedBall (p v) (d v) ∧
                  ENNReal.ofReal (∑ v ∈ t, d v) ≤ Q ∧
                  let B := (S j).projectionBaseOffSeamsAndSphere π y (r*u) t p d
                  IsOpen B ∧ IsCompact (g '' ((S j).position ⁻¹' Metric.sphere y (r*u))) ∧
                  ∀ w ∈ B, let D := connectedComponentIn B w
                    ∃ m' : ℕ,
                      (∀ v ∈ D, (U k ∩ g ⁻¹' {v}).Finite ∧ Nat.card ↥(U k ∩ g ⁻¹' {v}) = m') ∧
                      (0 < m' ↔ ∃ z ∈ U k, g z ∈ D) ∧
                      (0 < m' → D ⊆ g '' U k) ∧
                      (∃ s : ℝ, 0 < s ∧ Metric.ball w s ⊆ B) ∧
                      ∀ s : ℝ, 0 < s → Metric.ball w s ⊆ B →
                        (S j).HasProjectionGraphs P (U k) (Metric.ball w s) m' ∧
                        ∀ b : P ≃ₗᵢ[ℝ] ℂ, (m' : ℝ≥0∞) * volume (b '' Metric.ball w s) ≤
                          (S j).area (U k ∩ g ⁻¹' Metric.ball w s)

omit [T2Space M] [SecondCountableTopology M] [Nonempty M] [BorelSpace E] in
/-- Apply this directly to the last field of the prescribed-zoom
concentration theorem, retaining the same sequence, the same cuts and
the same family of projected holes. -/
public theorem HasSelectedGaussProjectionCovers.diskGraphs
    {S : ℕ → ProperImmersedSurfaceSlice M E} {Λ : Measure E} {Ω : ℝ}
    {x : E} {ε : ℝ≥0∞} {δ a b : ℝ}
    (h : HasSelectedGaussProjectionCovers S Λ Ω x ε δ a b) :
    HasSelectedGaussProjectionDiskGraphs S Λ Ω x ε δ a b := by
  obtain ⟨N,e,he,hCover,r,hr,c,hc,hΛ,hLate⟩ := h
  refine ⟨N,e,he,hCover,r,hr,c,hc,hΛ,?_⟩
  filter_upwards [hLate] with j hj
  obtain ⟨hFixed,m,u,hm,hu,hOut,hCurv,_,L,n,K,q,U,l,hLevels,hK,hSeamUnion,hDiam,
    hRegions,hDisj,hUnion,hLocal⟩ := hj
  refine ⟨hFixed,m,u,hm,hu,hOut,hCurv,L,n,K,q,U,l,hLevels,hK,hSeamUnion,hDiam,
    hRegions,hDisj,hUnion,?_⟩
  intro k P π g
  obtain ⟨hTiltK,hNull,t,p,d,hd,hD,hCoverD,hSum,hB,hSphere,_,hCov,hCharts,hBranch⟩ :=
    hLocal k
  refine ⟨hTiltK,hNull,t,p,d,hd,hD,hCoverD,hSum,hB,hSphere,?_⟩
  intro w hw D
  obtain ⟨_,_,_,m',hCount,hPos,hSurj,_⟩ := hBranch w hw
  refine ⟨m',hCount,hPos,hSurj,Metric.isOpen_iff.mp hB w hw,?_⟩
  intro s hs hDisk
  obtain ⟨hFin,hn⟩ := hCount w (mem_connectedComponentIn hw)
  refine ⟨(S j).projectionDiskGraphs_of_cover P hCov hCharts hs hDisk hFin hn,?_⟩
  intro b
  have hBudget := (S j).native_cover_fiber_card_mul_area_le_area P b
    (hRegions k).1.measurableSet Metric.isOpen_ball (convex_ball w s).isPreconnected
    (Metric.mem_ball_self hs) (hCov.mono hDisk) hFin
  change (Nat.card ↥(U k ∩ g ⁻¹' {w}) : ℝ≥0∞) * volume (b '' Metric.ball w s) ≤
    (S j).area (U k ∩ g ⁻¹' Metric.ball w s) at hBudget
  rw [hn] at hBudget
  exact hBudget

/-- Obtain disk charts directly from the selected-slice hypotheses. The
projection of the clipping sphere is removed even though it is null. -/
public theorem exists_gauss_patch_projection_disk_graphs_on_selected_smallCurvature_slices
    (S : ℕ → ProperImmersedSurfaceSlice M E)
    (hC3 : ∀ j i, ContDiffOn ℝ 3 ((S j).position ∘ (S j).inverse i) ((S j).charts i).target)
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (Λ : Measure E) [Λ.OuterRegular]
    (hV : VagueMeasureTendsto (fun j ↦ (S j).varifold) atTop W)
    (hA : VagueMeasureTendsto (fun j ↦ (S j).curvatureEnergyMeasure) atTop Λ)
    {Ω : ℝ} (hΩ₀ : 0 ≤ Ω)
    (hΩ : ∀ j y r, 0 < r →
      surfaceVarifoldMass (S j).varifold (Metric.ball y r) ≤ ENNReal.ofReal (Ω * r^2))
    {x : E} (hx : x ∈ (surfaceVarifoldMass W).support) {ε : ℝ≥0∞} (hSmall : Λ {x} < ε)
    {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a < b)
    (hTilt : 2 * Real.sqrt (b ^ 2 + 2 * δ * b) < 1) :
    HasSelectedGaussProjectionDiskGraphs S Λ Ω x ε δ a b := by
  exact (exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices
    S hC3 W Λ hV hA hΩ₀ hΩ hx hSmall hδ ha hab hTilt).diskGraphs

end LeanGeometry.Ilmanen1995
