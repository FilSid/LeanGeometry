module

public import LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
public import LeanGeometry.Ilmanen1995.RegularCutBoundary
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Compact regular material sphere levels -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [CM : ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E)

/-- The given material charts themselves form an atlas. This lets the
sphere level use the actual chart compatibility of the immersed slice. -/
@[expose, instance_reducible] public noncomputable def nativeMaterialAtlas : ChartedSpace Plane M where
  atlas := range S.charts
  chartAt x := S.charts (Classical.choose (S.cover x))
  mem_chart_source x := Classical.choose_spec (S.cover x)
  chart_mem_atlas x := mem_range_self (Classical.choose (S.cover x))

local notation "MC" => @ProperImmersedSurfaceSlice.charts M E _ CM _ _ _ S
local notation "MI" => @ProperImmersedSurfaceSlice.inverse M E _ CM _ _ _ S
local notation "MP" => @ProperImmersedSurfaceSlice.position M E _ CM _ _ _ S
local notation "MA" => @nativeMaterialAtlas M E _ CM _ _ _ S

/-- The material atlas is C² by the actual transition regularity. -/
public theorem isManifold_nativeMaterialAtlas :
    letI := MA
    IsManifold IP 2 M := by
  let _ := MA
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using
    (@ProperImmersedSurfaceSlice.transitions M E _ CM _ _ _ S i j)

/-- Regularity of a function in all supplied charts is manifold
regularity for this material atlas. -/
public theorem contMDiff_nativeMaterialAtlas
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : M → Y}
    (hg : ∀ j, ContDiffOn ℝ 2 (g ∘ MI j) (MC j).target) :
    letI := MA
    ContMDiff IP 𝓘(ℝ, Y) 2 g := by
  let _ := MA
  let _ := @isManifold_nativeMaterialAtlas M E _ CM _ _ _ S
  intro x
  let j := Classical.choose (@ProperImmersedSurfaceSlice.cover M E _ CM _ _ _ S x)
  have hx : x ∈ (MC j).source := Classical.choose_spec (@ProperImmersedSurfaceSlice.cover M E _ CM _ _ _ S x)
  have hct : ContDiffOn ℝ 2 (g ∘ (MC j).symm) (MC j).target :=
    (hg j).congr fun u hu ↦ (congrArg g (@ProperImmersedSurfaceSlice.inverse_eq M E _ CM _ _ _ S j u hu)).symm
  have hc := (hct _ ((MC j).map_source hx)).contDiffAt
    ((MC j).open_target.mem_nhds ((MC j).map_source hx))
  apply (contMDiffAt_iff_source_of_mem_source (mem_chart_source Plane x)).mpr
  have hmodel : Set.range IP = univ := (𝓘(ℝ, Plane)).range_eq_univ
  rw [hmodel]
  exact hc.contMDiffAt.contMDiffWithinAt

/-- A nonzero derivative computed in the selected actual native chart
is a nonzero manifold differential for the material atlas. -/
public theorem mvfderiv_ne_zero_nativeMaterialAtlas {g : M → ℝ}
    (hg : ∀ j, ContDiffOn ℝ 2 (g ∘ MI j) (MC j).target)
    {x : M} (hx : ∀ j, x ∈ (MC j).source →
      fderiv ℝ (g ∘ MI j) (MC j x) ≠ 0) :
    letI := MA
    mvfderiv IP g x ≠ 0 := by
  let _ := MA
  let _ := @isManifold_nativeMaterialAtlas M E _ CM _ _ _ S
  let j := Classical.choose (@ProperImmersedSurfaceSlice.cover M E _ CM _ _ _ S x)
  have hxj : x ∈ (MC j).source := Classical.choose_spec (@ProperImmersedSurfaceSlice.cover M E _ CM _ _ _ S x)
  have hz := (MC j).map_source hxj
  have hEq : g ∘ (MC j).symm =ᶠ[𝓝 (MC j x)] g ∘ MI j :=
    ((MC j).open_target.eventually_mem hz).mono fun u hu ↦
      (congrArg g (@ProperImmersedSurfaceSlice.inverse_eq M E _ CM _ _ _ S j u hu)).symm
  have hg' : ContMDiff IP IR 2 g := @contMDiff_nativeMaterialAtlas M E _ CM _ _ _ S _ _ _ g hg
  have hD := (hg' x).mdifferentiableAt (by norm_num)
  rw [hD.mvfderiv, (𝓘(ℝ, Plane)).range_eq_univ, fderivWithin_univ]
  change fderiv ℝ (g ∘ (MC j).symm) (MC j x) ≠ 0
  rw [hEq.fderiv_eq]
  exact hx j hxj

/-- The derivative of the material position is injective in the
native atlas, by the actual chartwise immersion hypothesis. -/
public theorem injective_mfderiv_position_nativeMaterialAtlas (x : M) :
    letI := MA
    Injective (mfderiv IP 𝓘(ℝ, E) MP x) := by
  let _ := MA
  let _ := @isManifold_nativeMaterialAtlas M E _ CM _ _ _ S
  let j := Classical.choose (@ProperImmersedSurfaceSlice.cover M E _ CM _ _ _ S x)
  have hxj : x ∈ (MC j).source :=
    Classical.choose_spec (@ProperImmersedSurfaceSlice.cover M E _ CM _ _ _ S x)
  have hz := (MC j).map_source hxj
  have hEq : MP ∘ (MC j).symm =ᶠ[𝓝 (MC j x)] MP ∘ MI j :=
    ((MC j).open_target.eventually_mem hz).mono fun u hu ↦
      (congrArg MP (@ProperImmersedSurfaceSlice.inverse_eq M E _ CM _ _ _ S j u hu)).symm
  have hF : ContMDiff IP 𝓘(ℝ,E) 2 MP :=
    @contMDiff_nativeMaterialAtlas M E _ CM _ _ _ S _ _ _ MP
      (@ProperImmersedSurfaceSlice.smooth M E _ CM _ _ _ S)
  rw [(hF x).mdifferentiableAt (by norm_num) |>.mfderiv,
    (𝓘(ℝ, Plane)).range_eq_univ,fderivWithin_univ]
  change Injective (fderiv ℝ (MP ∘ (MC j).symm) (MC j x))
  rw [hEq.fderiv_eq]
  have hStd : (![(1,0),(0,1)] : Fin 2 → Plane) = Module.Basis.finTwoProd ℝ := by
    funext i
    fin_cases i <;> simp
  have hFrame := @ProperImmersedSurfaceSlice.frameIndependent M E _ CM _ _ _ S j
    (MC j x) hz
  rw [hStd] at hFrame
  exact LinearMap.injective_of_linearIndependent
    (f := (fderiv ℝ (MP ∘ MI j) (MC j x)).toLinearMap) (Module.Basis.finTwoProd ℝ).span_eq hFrame

/-- The genuine position parametrized by any restricted level chart is
C² in that chart and has nonzero ordinary derivative at each parameter. -/
public theorem regularLevelChart_position_smooth_nonzero
    {P : Set M} {a : ℝ} (c : OpenPartialHomeomorph P ℝ)
    (e : OpenPartialHomeomorph M Plane)
    (hTar : c.target = {s | (a,s) ∈ e.target})
    (hRead : ∀ s ∈ c.target, (c.symm s).val = e.symm (a,s))
    (hDiff : letI := MA; ContMDiffOn IP IP 2 e e.source)
    (hInv : letI := MA; ContMDiffOn IP IP 2 e.symm e.target) :
    ContDiffOn ℝ 2 (fun t ↦ MP (c.symm t).val) c.target ∧
      ∀ s ∈ c.target, deriv (fun t ↦ MP (c.symm t).val) s ≠ 0 := by
  let _ := MA
  let _ := @isManifold_nativeMaterialAtlas M E _ CM _ _ _ S
  have hF : ContMDiff IP 𝓘(ℝ,E) 2 MP :=
    @contMDiff_nativeMaterialAtlas M E _ CM _ _ _ S _ _ _ MP
      (@ProperImmersedSurfaceSlice.smooth M E _ CM _ _ _ S)
  have hZ {s : ℝ} (hs : s ∈ c.target) : (a,s) ∈ e.target := by
    rw [hTar] at hs
    exact hs
  have hC : ContDiffOn ℝ 2 (MP ∘ e.symm) e.target :=
    (hF.comp_contMDiffOn hInv).contDiffOn
  have hP : ContDiff ℝ 2 (fun t : ℝ ↦ (a,t)) := contDiff_const.prodMk contDiff_id
  refine ⟨(hC.comp hP.contDiffOn (fun _ hs ↦ hZ hs)).congr
    (fun t ht ↦ congrArg MP (hRead t ht)),?_⟩
  intro s hs
  have hE : e.MDifferentiable IP IP :=
    ⟨hDiff.mdifferentiableOn (by norm_num),hInv.mdifferentiableOn (by norm_num)⟩
  have hDv : DifferentiableAt ℝ (MP ∘ e.symm) (a,s) :=
    ((hC _ (hZ hs)).contDiffAt (e.open_target.mem_nhds (hZ hs))).differentiableAt (by norm_num)
  have hJ : Injective (fderiv ℝ (MP ∘ e.symm) (a,s)) := by
    have hComp := mfderiv_comp (a,s) (hF.mdifferentiable (by norm_num) _)
      (hE.mdifferentiableAt_symm (hZ hs))
    rw [mfderiv_eq_fderiv] at hComp
    change fderiv ℝ (MP ∘ e.symm) (a,s) = _ at hComp
    rw [hComp]
    exact (@injective_mfderiv_position_nativeMaterialAtlas M E _ CM _ _ _ S _).comp
      (hE.symm.mfderiv_injective (hZ hs))
  have hEq : (fun t ↦ MP (c.symm t).val) =ᶠ[𝓝 s] (fun t ↦ (MP ∘ e.symm) (a,t)) :=
    (c.open_target.eventually_mem hs).mono fun t ht ↦ congrArg MP (hRead t ht)
  rw [hEq.deriv_eq]
  exact deriv_regular_level_curve_ne_zero hDv hJ

variable [FiniteDimensional ℝ E]

/-- The actual preimage of a regular sphere is compact and is a C²
one-manifold. Each connected component is compact and open in the
level. The level atlas is the restriction of actual material product
charts of the squared distance, and its inclusion and ambient
immersion are C² in that atlas. -/
public theorem exists_sphereLevel_components (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (MC j).source → ‖MP x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖MP (MI j z) - y‖ ^ 2) (MC j x) ≠ 0) :
    let L : Set M := MP ⁻¹' Metric.sphere y r
    IsCompact L ∧ ∃ A : ChartedSpace ℝ L,
      letI : ChartedSpace Plane M := MA
      letI : ChartedSpace ℝ L := A
      IsManifold IR 2 L ∧ BoundarylessManifold IR L ∧
      ContMDiff IR IP 2 (Subtype.val : L → M) ∧
      ContMDiff IR 𝓘(ℝ, E) 2 (MP ∘ (Subtype.val : L → M)) ∧
      Finite (ConnectedComponents L) ∧
      (∀ p : L, IsCompact (connectedComponent p) ∧ IsOpen (connectedComponent p) ∧
        IsConnected (connectedComponent p)) ∧
      ∀ c ∈ A.atlas, ∃ e : OpenPartialHomeomorph M Plane,
        c.source = Subtype.val ⁻¹' e.source ∧ c.target = {s | (r ^ 2, s) ∈ e.target} ∧
        ContMDiffOn IP IP 2 e e.source ∧ ContMDiffOn IP IP 2 e.symm e.target ∧
        (∀ p ∈ e.source, (e p).1 = ‖MP p - y‖ ^ 2) ∧
        (∀ p ∈ c.source, c p = (e p.val).2) ∧
        ∀ s ∈ c.target, (c.symm s).val = e.symm (r ^ 2, s) := by
  dsimp only
  let L := MP ⁻¹' Metric.sphere y r
  let ρ (p : M) := ‖MP p - y‖ ^ 2
  have hK : IsCompact L := S.proper.isCompact_preimage (isCompact_sphere y r)
  have hL : {p ∈ (univ : Set M) | ρ p = r ^ 2} = L := by
    ext p
    change p ∈ (univ : Set M) ∧ ρ p = r ^ 2 ↔ MP p ∈ Metric.sphere y r
    rw [and_iff_right (mem_univ p),Metric.mem_sphere,dist_eq_norm]
    exact sq_eq_sq₀ (norm_nonneg _) hr
  refine ⟨hK,?_⟩
  let P (L : Set M) : Prop := ∃ A : ChartedSpace ℝ L,
      letI : ChartedSpace Plane M := MA
      letI : ChartedSpace ℝ L := A
      IsManifold IR 2 L ∧ BoundarylessManifold IR L ∧
      ContMDiff IR IP 2 (Subtype.val : L → M) ∧
      ContMDiff IR 𝓘(ℝ, E) 2 (MP ∘ (Subtype.val : L → M)) ∧
      Finite (ConnectedComponents L) ∧
      (∀ p : L, IsCompact (connectedComponent p) ∧ IsOpen (connectedComponent p) ∧
        IsConnected (connectedComponent p)) ∧
      ∀ c ∈ A.atlas, ∃ e : OpenPartialHomeomorph M Plane,
        c.source = Subtype.val ⁻¹' e.source ∧ c.target = {s | (r ^ 2, s) ∈ e.target} ∧
        ContMDiffOn IP IP 2 e e.source ∧ ContMDiffOn IP IP 2 e.symm e.target ∧
        (∀ p ∈ e.source, (e p).1 = ‖MP p - y‖ ^ 2) ∧
        (∀ p ∈ c.source, c p = (e p.val).2) ∧
        ∀ s ∈ c.target, (c.symm s).val = e.symm (r ^ 2, s)
  change P L
  rw [← hL]
  unfold P
  let _ := MA
  let _ := @isManifold_nativeMaterialAtlas M E _ CM _ _ _ S
  have hC : ∀ j, ContDiffOn ℝ 2 (ρ ∘ MI j) (MC j).target := fun j ↦
    (((@ProperImmersedSurfaceSlice.smooth M E _ CM _ _ _ S) j).sub contDiffOn_const).norm_sq ℝ
  have hρ : ContMDiff IP IR 2 ρ := @contMDiff_nativeMaterialAtlas M E _ CM _ _ _ S _ _ _ ρ hC
  have hρReg : ∀ p ∈ (univ : Set M), ρ p = r ^ 2 → mvfderiv IP ρ p ≠ 0 :=
    fun p _ hp ↦ @mvfderiv_ne_zero_nativeMaterialAtlas M E _ CM _ _ _ S ρ hC p (fun j hj ↦ hReg j p hj hp)
  obtain ⟨A,hA,hInc,hCharts⟩ :=
    exists_isManifold_regular_level (n := 2) (by norm_num) isOpen_univ hρ.contMDiffOn hρReg
  let _ := A
  let _ := hA
  have : CompactSpace {p ∈ (univ : Set M) | ρ p = r ^ 2} :=
    isCompact_iff_compactSpace.mp (hL.symm ▸ hK)
  have : LocallyConnectedSpace {p ∈ (univ : Set M) | ρ p = r ^ 2} :=
    ChartedSpace.locallyConnectedSpace ℝ _
  exact ⟨A,hA,inferInstance,hInc,(@contMDiff_nativeMaterialAtlas M E _ CM _ _ _ S _ _ _ MP
      (@ProperImmersedSurfaceSlice.smooth M E _ CM _ _ _ S)).comp hInc,
    inferInstance,fun _ ↦ ⟨isClosed_connectedComponent.isCompact,
      isOpen_connectedComponent,isConnected_connectedComponent⟩,hCharts⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The radial chart regularity needed for the sphere level follows from
the arrangement's actual sphere score. -/
public theorem RegularBallCoordinateArrangement.sphereLevel_chart_regular
    {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : ProperImmersedSurfaceSlice M E}
    {y : E} {r : ℝ} (D : RegularBallCoordinateArrangement S y r)
    (j : ℕ) (x : M) (hx : x ∈ (S.charts j).source) (h : ‖S.position x - y‖ ^ 2 = r ^ 2) :
    fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0 := by
  have hZero : D.score none x = 0 := by rw [D.boundary_score,h,sub_self]
  have hDiff := D.regular j x hx none hZero
  have hEq : D.score none ∘ S.inverse j =
      fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2 - r ^ 2 :=
    funext fun z ↦ D.boundary_score (S.inverse j z)
  rw [hEq,fderiv_sub_const] at hDiff
  exact hDiff

/-- Around any point of a regular-level chart, the actual chart can
be restricted to an arbitrarily small open interval. The restriction
retains both directions of the parameterization. -/
public theorem exists_regularLevel_interval_chart
    {L : Type*} [TopologicalSpace L] (c : OpenPartialHomeomorph L ℝ)
    {p : L} (hp : p ∈ c.source) (V : Set L) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (a b : ℝ) (d : OpenPartialHomeomorph L ℝ),
      a < c p ∧ c p < b ∧ p ∈ d.source ∧ d.source ⊆ c.source ∩ V ∧ d.target = Ioo a b ∧
      (d : L → ℝ) = c ∧ (d.symm : ℝ → L) = c.symm ∧ IsConnected d.source := by
  have hOpen : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.isOpen_inter_preimage_symm hV
  have hMem : c p ∈ c.target ∩ c.symm ⁻¹' V := by
    refine ⟨c.map_source hp,?_⟩
    change c.symm (c p) ∈ V
    rwa [c.left_inv hp]
  obtain ⟨a,b,hab,hSub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hOpen.mem_nhds hMem)
  let d := c.trans (OpenPartialHomeomorph.ofSet (Ioo a b) isOpen_Ioo)
  have hT : d.target = Ioo a b := by
    change Ioo a b ∩ c.target = Ioo a b
    exact inter_eq_left.mpr (hSub.trans inter_subset_left)
  have hSource : d.source ⊆ c.source ∩ V := by
    intro x hx
    change x ∈ c.source ∧ c x ∈ Ioo a b at hx
    exact ⟨hx.1,c.left_inv hx.1 ▸ (hSub hx.2).2⟩
  have hConn : IsConnected d.source := by
    rw [← d.symm_image_target_eq_source,hT]
    have hC := d.continuousOn_symm
    rw [hT] at hC
    exact (isConnected_Ioo (hab.1.trans hab.2)).image _ hC
  exact ⟨a,b,d,hab.1,hab.2,⟨hp,hab⟩,hSource,hT,rfl,rfl,hConn⟩

/-- Each actual connected component of a compact one-manifold with real
coordinate model inherits a compact connected manifold without boundary. -/
public theorem exists_compact_connectedComponent_regularLevel_manifold
    {L : Type*} [TopologicalSpace L] [ChartedSpace ℝ L] [IsManifold IR 2 L] [CompactSpace L]
    (p : L) :
    ∃ hO : IsOpen (connectedComponent p),
      let O : TopologicalSpace.Opens L := ⟨connectedComponent p,hO⟩
      CompactSpace O ∧ ConnectedSpace O ∧ IsManifold IR 2 O ∧ BoundarylessManifold IR O := by
  have : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace ℝ L
  exact ⟨isOpen_connectedComponent,isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact,
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent,inferInstance,inferInstance⟩

end LeanGeometry.Ilmanen1995
