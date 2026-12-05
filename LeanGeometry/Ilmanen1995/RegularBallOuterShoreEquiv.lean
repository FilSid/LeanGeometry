module

public import LeanGeometry.Ilmanen1995.RegularBallOuterShoreFibers
public import LeanGeometry.Ilmanen1995.RegularBallCommonChordNodes

/-! # The actual outer-edge visit partition of the chosen material panels -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology

local notation "Plane" => ℝ × ℝ
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable {G : ι → Set M} (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {x | D.score (owner i) x = 0})
  (hScoreCover : ∀ l, {x | D.score l x = 0} ⊆ ⋃ i : {i // owner i = l}, G i.val)
  {γ : ι → ℝ → M} {a b : ι → ℝ} {n : ι → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b G n p)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "O" => Σ i, Fin (n i)
local notation "α" => periodicGraphEdgePath γ p
local notation "Γ" => Sum.elim α F.path

local notation "FinEdge" => (Σ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i))

/-- The underlying original period of a sphere edge is a component
of the material level set, including when the component index is empty. -/
@[expose] public def isOuterSphereEdge (e : FinEdge) : Prop :=
  match e.1 with
  | .inl d => owner d.1 = none
  | .inr _ => False

/-- The physical interior edges are the slits and the pieces of
auxiliary circles lying in the open radial cut. The midpoint is an
open-arc point of the same common refinement. -/
@[expose] public def isOuterInteriorEdge (e : FinEdge) : Prop :=
  match e.1 with
  | .inl d => owner d.1 ≠ none ∧ D.score none (periodicGraphEdgePath Γ q e (1/2)) < 0
  | .inr _ => True

include hOwner hScoreCover graph data in
set_option maxHeartbeats 1200000 in
/-- Across all actual material faces, each retained physical interior
edge has two visits and each sphere edge has one. Edges outside the
radial cut contribute no catalogue visits. The equivalence preserves
the actual physical refined edge on both summands. -/
public theorem exists_actualOuterShore_equiv (hr : 0 ≤ r) :
    let Inner := {e : FinEdge // D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e}
    let Sphere := {e : FinEdge // D.isOuterSphereEdge owner F e}
    ∃ v : (Σ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.RefinedBoundaryOpenShore α q f) ≃ (Inner × Bool) ⊕ Sphere,
      ∀ (s : Σ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.RefinedBoundaryOpenShore α q f),
        Sum.elim (fun z : Inner × Bool ↦ z.1.val) (fun z : Sphere ↦ z.val) (v s) = s.2.1 := by
  intro Inner Sphere
  classical
  let L (e : FinEdge) := {s : Bool // D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e}
  let R (e : FinEdge) := PLift (D.isOuterSphereEdge owner F e)
  let X (e : FinEdge) := Σ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.RefinedOpenShoreLabel α q f e
  have hLeft (e : FinEdge) (he : D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e)
      (hn : ¬ D.isOuterSphereEdge owner F e) (k : X e ≃ Bool) :
      Nonempty (X e ≃ L e ⊕ R e) := by
    let f (x : X e) : L e ⊕ R e := .inl ⟨k x,he⟩
    refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
    · intro x y h
      exact k.injective (congrArg Subtype.val (Sum.inl.inj h))
    · rintro (⟨u,_⟩ | ⟨hs⟩)
      · exact ⟨k.symm u,congrArg Sum.inl (Subtype.ext (k.apply_symm_apply u))⟩
      · exact (hn hs.down).elim
  have hRight (e : FinEdge) (he : ¬ D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e)
      (hs : D.isOuterSphereEdge owner F e) [Unique (X e)] :
      Nonempty (X e ≃ L e ⊕ R e) := by
    let f (_ : X e) : L e ⊕ R e := .inr ⟨hs⟩
    refine ⟨Equiv.ofBijective f ⟨fun x y _ ↦ Subsingleton.elim x y,?_⟩⟩
    rintro (⟨_,h⟩ | ⟨h⟩)
    · exact (he h).elim
    · exact ⟨default,rfl⟩
  have hLocal (e : FinEdge) : Nonempty (X e ≃ L e ⊕ R e) := by
    rcases e with ⟨w,j⟩
    cases w with
    | inr c =>
      obtain ⟨k,_⟩ := F.exists_actualSlit_shoreFiberEquiv α q c j
      exact hLeft ⟨Sum.inr c,j⟩ trivial id k
    | inl d =>
      let e : FinEdge := ⟨Sum.inl d,j⟩
      let t : I° := ⟨1/2,by norm_num,by norm_num⟩
      let x := periodicGraphEdgePath Γ q e t.val
      have hEdge : x ∈ periodicGraphOpenEdge Γ q e :=
        data.interior e ▸ mem_image_of_mem _ t.property
      have hScore := D.active_score_on_indexed_common_refined_original_edge
        owner hOwner hScoreCover graph F data d j (show x ∈ periodicGraphOpenEdge Γ q ⟨Sum.inl d,j⟩ from hEdge)
      have hFib := D.actualOriginal_shoreFiber owner hOwner hScoreCover graph F data hr d j t
      by_cases hs : owner d.1 = none
      · have hZero : D.score none x = 0 := hs ▸ hScore.1
        obtain ⟨E,_⟩ := hFib.1 hZero.le
        let Q := {s : Bool // owner d.1 = none → s = false}
        let _ : Unique Q :=
          ⟨⟨⟨false,fun _ ↦ rfl⟩⟩,fun z ↦ Subtype.ext (z.property hs)⟩
        let _ : Unique (X e) :=
          ⟨⟨E.symm (default : Q)⟩,fun z ↦ E.injective
            ((Subsingleton.elim (E z) (default : Q)).trans (E.apply_symm_apply _).symm)⟩
        exact hRight e (fun h ↦ h.1 hs) hs
      · rcases lt_or_gt_of_ne (hScore.2 none (Ne.symm hs)) with hNeg | hPos
        · obtain ⟨E,_⟩ := hFib.1 hNeg.le
          let Q := {s : Bool // owner d.1 = none → s = false}
          let B : Q ≃ Bool :=
            ⟨Subtype.val,fun z ↦ ⟨z,fun h ↦ (hs h).elim⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
          exact hLeft e ⟨hs,hNeg⟩ hs (E.trans B)
        · let _ : IsEmpty (X e) := hFib.2 hPos
          let _ : IsEmpty (L e ⊕ R e) := ⟨fun z ↦ z.elim
            (fun h ↦ (not_lt_of_ge hPos.le) h.property.2) (fun h ↦ hs h.down)⟩
          exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let toEdge : (Σ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.RefinedBoundaryOpenShore α q f) ≃ (Σ e : FinEdge, X e) :=
    ⟨fun ⟨f,e,b⟩ ↦ ⟨e,f,b⟩,fun ⟨e,f,b⟩ ↦ ⟨f,e,b⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let inlEquiv : (Σ e : FinEdge, L e) ≃ Inner × Bool :=
    ⟨fun ⟨e,b⟩ ↦ (⟨e,b.property⟩,b.val),fun ⟨e,b⟩ ↦ ⟨e.val,⟨b,e.property⟩⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let inrEquiv : (Σ e : FinEdge, R e) ≃ Sphere := Equiv.sigmaPLiftEquivSubtype _
  let Q := Equiv.sigmaCongrRight (fun e ↦ Classical.choice (hLocal e))
  let v := toEdge.trans (Q.trans ((Equiv.sigmaSumDistrib L R).trans (Equiv.sumCongr inlEquiv inrEquiv)))
  refine ⟨v,?_⟩
  rintro ⟨f,e,z⟩
  change Sum.elim _ _ (Sum.map inlEquiv inrEquiv
    ((Classical.choice (hLocal e) ⟨f,z⟩).map (Sigma.mk e) (Sigma.mk e))) = e
  cases Classical.choice (hLocal e) ⟨f,z⟩ <;> rfl


include hOwner hScoreCover graph data in
/-- The retained closed material walks of the selected marked cores
carry precisely the physical outer shore catalogue. The underlying
physical edge on either summand is the actual dart of that visit. -/
public theorem exists_nativeOuterVisitEquiv (hr : 0 ≤ r) {k : ℕ}
    (d : RegularBallSharedChordData F k (materialSlitEdgePath Γ q))
    (labels : RegularBallSharedChordShoreLabels d) :
    let Inner := {e : FinEdge // D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e}
    let Sphere := {e : FinEdge // D.isOuterSphereEdge owner F e}
    ∃ v : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere,
      ∀ s, Sum.elim (fun z : Inner × Bool ↦ z.1.val) (fun z : Sphere ↦ z.val) (v s) =
        (d.dart s.1 s.2).1 := by
  intro Inner Sphere
  obtain ⟨e,hE⟩ := D.exists_actualOuterShore_equiv owner hOwner hScoreCover graph F data hr
  let q₀ := Equiv.sigmaCongrRight (fun f ↦ (labels.order f).trans (labels.index f))
  refine ⟨q₀.trans e,?_⟩
  intro s
  change Sum.elim _ _ (e (q₀ s)) = (d.dart s.1 s.2).1
  rw [hE,labels.dart_eq]
  rfl

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
