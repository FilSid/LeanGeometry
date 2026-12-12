module

public import LeanGeometry.GMT.QValued.DLSPoincareVolume
public import LeanGeometry.GMT.QValued.DLSTraceChartGeometry
import LeanGeometry.GMT.QValued.DLSTraceBall

/-!
# Lipschitz neighborhoods on Riemannian manifolds

The local domain convention is that at a boundary point there is a
neighborhood whose intersection with the domain, in coordinates, is a
connected Lipschitz open set. Compactness of the closure is separate.
For interior points the required patches are ordinary coordinate balls.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Set Metric TopologicalSpace Bundle FiberBundle TauCeti
open scoped NNReal ENNReal Topology Manifold RealInnerProductSpace

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Source (m+1)) M]
    [IsManifold 𝓘(ℝ, Source (m+1)) 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
    [IsContinuousRiemannianBundle (Source (m+1)) (fun x : M => TangentSpace 𝓘(ℝ, Source (m+1)) x)]
local notation "X" => Source (m+1)
local notation "J" => 𝓘(ℝ, X)
local notation "vol" => riemannianVolume J M

variable [T2Space M]

omit [IsManifold J 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContinuousRiemannianBundle X (fun x : M => TangentSpace J x)] in
private theorem exists_chart_ball {s : Set M} (hs : IsOpen s) {x : M} (hx : x ∈ s) :
    ∃ (V : Set M) (r : ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ s ∧ 0 < r ∧
      IsCompact (closure V) ∧ closure V ⊆ (chartAt X x).source ∧
      (chartAt X x) '' V = ball (chartAt X x x) r := by
  let e := chartAt X x
  have hxs : x ∈ e.source := mem_chart_source X x
  have hho := e.isOpen_image_of_subset_source (hs.inter e.open_source) inter_subset_right
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hho.mem_nhds (show e x ∈ e '' (s ∩ e.source) from ⟨x,⟨hx,hxs⟩,rfl⟩))
  have ht : closedBall (e x) r ⊆ e.target := by
    rintro y hy
    obtain ⟨z,hz,rfl⟩ := hb hy
    exact e.map_source hz.2
  have hbt : ball (e x) r ⊆ e.target := ball_subset_closedBall.trans ht
  let V := e.symm '' ball (e x) r
  let K := e.symm '' closedBall (e x) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono ht)
  have hsub : closure V ⊆ K := closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
  refine ⟨V,r,e.symm.isOpen_image_of_subset_source isOpen_ball hbt,
    ⟨e x,mem_ball_self hr,e.left_inv hxs⟩,?_,hr,hK.closure_of_subset (image_mono
      ball_subset_closedBall),?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hb (ball_subset_closedBall hy)
    rw [e.left_inv hz.2]
    exact hz.1
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := hsub hz
    exact e.map_target (ht hy)
  · refine Subset.antisymm ?_ (fun y hy => ⟨e.symm y,⟨y,hy,rfl⟩,e.right_inv (hbt hy)⟩)
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [e.right_inv (hbt hy)]

/-- Riemannian volume charges every nonempty open set. -/
theorem dls_riemannian_open_pos {s : Set M} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < vol s := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨V,r,ho,hv,hsub,hr,hk,ha,he⟩ := exists_chart_ball (m := m) hs hx
  let e := chartAt X x
  have hV : V ⊆ e.source := subset_closure.trans ha
  have heo := e.isOpen_image_of_subset_source ho hV
  have hem : AEMeasurable e.symm (volume.restrict (e '' V)) :=
    (e.continuousOn_symm.mono (e.image_source_eq_target ▸ image_mono hV)).aemeasurable
      heo.measurableSet
  obtain ⟨_,D,_,_,_,_,_,hd⟩ := dls_riemannian_volume_comparison volume x ho ⟨x,hv⟩ hk ha
  have h := hd univ
  rw [Measure.map_apply_of_aemeasurable hem MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul,he] at h
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz,mul_zero] at h
  exact (not_lt_of_ge h) (isOpen_ball.measure_pos volume ⟨_,mem_ball_self hr⟩)

/-- The local Lipschitz domain condition, in preferred manifold charts.
The Euclidean boundary condition is the local graph condition of DLS.
The coordinate patch can be chosen relatively compact in its chart. -/
@[expose] def IsDLSRiemannianLipschitzDomain (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Source (m+1)) M] (s : Set M) : Prop :=
  ∀ x ∈ frontier s, ∃ (a : M) (V : Set M) (W : Opens (Source (m+1))),
    IsOpen V ∧ x ∈ V ∧ IsCompact (closure (s ∩ V)) ∧
    closure (s ∩ V) ⊆ (chartAt (Source (m+1)) a).source ∧
    (chartAt (Source (m+1)) a) '' (s ∩ V) = (W : Set (Source (m+1))) ∧
    IsConnected (W : Set (Source (m+1))) ∧ IsDLSLipschitzDomain W

omit [IsManifold J 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M => TangentSpace J x)]
    [IsContinuousRiemannianBundle X (fun x : M => TangentSpace J x)] in
/-- The chart condition then holds at every point of the closure, since a
sufficiently small coordinate ball works at an interior point. -/
theorem IsDLSRiemannianLipschitzDomain.patch {s : Set M}
    (h : IsDLSRiemannianLipschitzDomain m s) (hs : IsOpen s) {x : M} (hx : x ∈ closure s) :
    ∃ (a : M) (V : Set M) (W : Opens X),
      IsOpen V ∧ x ∈ V ∧ IsCompact (closure (s ∩ V)) ∧
      closure (s ∩ V) ⊆ (chartAt X a).source ∧ (chartAt X a) '' (s ∩ V) = (W : Set X) ∧
      IsConnected (W : Set X) ∧ IsDLSLipschitzDomain W := by
  by_cases hx' : x ∈ s
  · obtain ⟨V,r,ho,hv,hsub,hr,hk,ha,he⟩ := exists_chart_ball (m := m) hs hx'
    refine ⟨x,V,⟨ball (chartAt X x x) r,isOpen_ball⟩,ho,hv,?_⟩
    rw [inter_eq_self_of_subset_right hsub]
    exact ⟨hk,ha,he,(convex_ball _ _).isConnected ⟨_,mem_ball_self hr⟩,
      IsDLSLipschitzDomain.ball _ _⟩
  exact h x ⟨hx,fun hi => hx' (interior_subset hi)⟩

end LeanGeometry.QValued
