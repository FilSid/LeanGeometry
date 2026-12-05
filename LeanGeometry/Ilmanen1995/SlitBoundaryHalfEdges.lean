module

public import LeanGeometry.Ilmanen1995.EmbeddedPeriodicEdgeGraph
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.FinCases

/-! # Cut-open boundary occurrences and their material projection -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Equiv Function Set Topology

local notation "I" => unitInterval
local notation "I°" => Ioo (0 : ℝ) 1

variable {D X : Type*}

/-- Interior points retain their full directed occurrence index. At a
terminal interval endpoint the corner belongs to the next occurrence. -/
@[expose] public noncomputable def slitBoundaryKey (next : Perm D) (z : D × I) : (D × I°) ⊕ D :=
  if h₀ : z.2 = 0 then .inr z.1 else if h₁ : z.2 = 1 then .inr (next z.1)
  else .inl (z.1,⟨z.2.val,
    lt_of_le_of_ne z.2.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
    lt_of_le_of_ne z.2.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩)

/-- The abstract cut-open boundary is obtained by identifying only the
end of an occurrence interval and the start of its successor interval. -/
public abbrev SlitBoundaryOccurrence (next : Perm D) :=
  Quotient (Setoid.ker (slitBoundaryKey next))

/-- The point of a named occurrence interval in the cut-open boundary. -/
@[expose] public noncomputable def slitBoundaryPoint (next : Perm D) (d : D) (t : I) :
    SlitBoundaryOccurrence next :=
  Quotient.mk _ (d,t)

/-- Corner visits are represented by outgoing occurrences. Several
corner visits can project to the same physical material vertex. -/
@[expose] public noncomputable def slitBoundaryCorner (next : Perm D) (d : D) : SlitBoundaryOccurrence next :=
  slitBoundaryPoint next d 0

private theorem slitBoundaryKey_start (next : Perm D) (d : D) :
    slitBoundaryKey next (d,0) = .inr d := by
  simp [slitBoundaryKey]

private theorem slitBoundaryKey_end (next : Perm D) (d : D) :
    slitBoundaryKey next (d,1) = .inr (next d) := by
  simp [slitBoundaryKey]

private theorem slitBoundaryKey_interior (next : Perm D) (d : D) (t : I°) :
    slitBoundaryKey next (d,⟨t.val,Ioo_subset_Icc_self t.property⟩) = .inl (d,t) := by
  have h₀ : (⟨t.val,Ioo_subset_Icc_self t.property⟩ : I) ≠ 0 :=
    fun h ↦ t.property.1.ne' (congrArg (Subtype.val : I → ℝ) h)
  have h₁ : (⟨t.val,Ioo_subset_Icc_self t.property⟩ : I) ≠ 1 :=
    fun h ↦ t.property.2.ne (congrArg (Subtype.val : I → ℝ) h)
  simp [slitBoundaryKey,h₀,h₁]

/-- Travelling through an occurrence arrives at the start of its
canonical successor in the actual quotient of occurrence intervals. -/
public theorem slitBoundaryPoint_end (next : Perm D) (d : D) :
    slitBoundaryPoint next d 1 = slitBoundaryCorner next (next d) := by
  apply Quotient.sound
  change slitBoundaryKey next (d,1) = slitBoundaryKey next (next d,0)
  rw [slitBoundaryKey_end,slitBoundaryKey_start]

/-- A repeated visit to one material vertex gives a different
cut-open corner whenever its outgoing occurrence is different. -/
public theorem slitBoundaryCorner_injective (next : Perm D) :
    Injective (slitBoundaryCorner next) := by
  intro d e h
  have he := Quotient.exact h
  change slitBoundaryKey next (d,0) = slitBoundaryKey next (e,0) at he
  rw [slitBoundaryKey_start,slitBoundaryKey_start] at he
  exact Sum.inr.inj he

/-- Interior occurrence points keep both their directed occurrence
index and their parameter, even for two traversals of one material arc. -/
public theorem slitBoundaryPoint_interior_eq_iff (next : Perm D)
    (d e : D) (s t : I°) :
    slitBoundaryPoint next d ⟨s.val,Ioo_subset_Icc_self s.property⟩ =
        slitBoundaryPoint next e ⟨t.val,Ioo_subset_Icc_self t.property⟩ ↔ d = e ∧ s = t := by
  constructor
  · intro h
    have h' := Quotient.exact h
    change slitBoundaryKey next (d,⟨s.val,Ioo_subset_Icc_self s.property⟩) =
      slitBoundaryKey next (e,⟨t.val,Ioo_subset_Icc_self t.property⟩) at h'
    rw [slitBoundaryKey_interior,slitBoundaryKey_interior] at h'
    exact Prod.mk.inj (Sum.inl.inj h')
  · rintro ⟨rfl,rfl⟩
    rfl

/-- No interior occurrence point is identified with any corner. -/
public theorem slitBoundaryPoint_interior_ne_corner (next : Perm D)
    (d e : D) (t : I°) :
    slitBoundaryPoint next d ⟨t.val,Ioo_subset_Icc_self t.property⟩ ≠ slitBoundaryCorner next e := by
  intro h
  have h' := Quotient.exact h
  change slitBoundaryKey next (d,⟨t.val,Ioo_subset_Icc_self t.property⟩) =
    slitBoundaryKey next (e,0) at h'
  rw [slitBoundaryKey_interior,slitBoundaryKey_start] at h'
  simp at h'

private def slitBoundaryKeyValue (path : D → I → X) : (D × I°) ⊕ D → X
  | .inl (d,t) => path d ⟨t.val,Ioo_subset_Icc_self t.property⟩
  | .inr d => path d 0

private theorem slitBoundaryKeyValue_read (next : Perm D) (path : D → I → X)
    (hEnd : ∀ d, path d 1 = path (next d) 0) (z : D × I) :
    slitBoundaryKeyValue path (slitBoundaryKey next z) = path z.1 z.2 := by
  rcases z with ⟨d,t⟩
  by_cases h₀ : t = 0
  · subst t
    rw [slitBoundaryKey_start]
    rfl
  by_cases h₁ : t = 1
  · subst t
    rw [slitBoundaryKey_end]
    exact (hEnd d).symm
  · have ht : (t.val : ℝ) ∈ I° :=
      ⟨lt_of_le_of_ne t.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
        lt_of_le_of_ne t.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
    let u : I° := ⟨t.val,ht⟩
    change slitBoundaryKeyValue path (slitBoundaryKey next
      (d,⟨u.val,Ioo_subset_Icc_self u.property⟩)) = path d t
    rw [slitBoundaryKey_interior]
    rfl

/-- The material parametrization descends to the cut-open occurrence
space as soon as actual material endpoints agree at each continuation. -/
@[expose] public noncomputable def slitBoundaryProjection (next : Perm D) (path : D → I → X)
    (hEnd : ∀ d, path d 1 = path (next d) 0) : SlitBoundaryOccurrence next → X :=
  Quotient.lift (fun z : D × I ↦ path z.1 z.2) (fun x y h ↦ by
    change slitBoundaryKey next x = slitBoundaryKey next y at h
    rw [← slitBoundaryKeyValue_read next path hEnd x,
      ← slitBoundaryKeyValue_read next path hEnd y,h])

@[simp] public theorem slitBoundaryProjection_apply (next : Perm D) (path : D → I → X)
    (hEnd : ∀ d, path d 1 = path (next d) 0) (d : D) (t : I) :
    slitBoundaryProjection next path hEnd (slitBoundaryPoint next d t) = path d t := rfl

/-- Every occurrence interval maps continuously into the cut-open
boundary with the quotient topology. -/
public theorem continuous_slitBoundaryPoint [TopologicalSpace D] (next : Perm D) (d : D) :
    Continuous (slitBoundaryPoint next d) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

/-- Continuous traversal of each material edge produces a continuous
projection of the cut-open boundary. Distinct visits are retained by
the domain of this map. -/
public theorem continuous_slitBoundaryProjection [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace X] (next : Perm D) (path : D → I → X)
    (hEnd : ∀ d, path d 1 = path (next d) 0) (hC : ∀ d, Continuous (path d)) :
    Continuous (slitBoundaryProjection next path hEnd) := by
  have hFun : Continuous (fun z : D × I ↦ path z.1 z.2) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hZ : ∀ᶠ y : D × I in nhds z, y.1 = z.1 :=
      continuous_fst.continuousAt.eventually (isOpen_discrete ({z.1} : Set D) |>.mem_nhds (mem_singleton _))
    apply ((hC z.1).comp continuous_snd).continuousAt.congr_of_eventuallyEq
    exact hZ.mono fun y h ↦ by change path y.1 y.2 = path z.1 y.2; rw [h]
  exact hFun.quotient_lift _


section DirectedBanks

variable {Edge : Type*}

/-- The two directed occurrences of one material edge have opposite
starting endpoints. Which physical bank is kept on the chosen side is
read separately from the oriented endpoint ray. -/
@[expose] public def slitDartReverse (Edge : Type*) : Perm (Edge × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv := by rintro ⟨d,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨d,b⟩; cases b <;> rfl

/-- Cross the material edge and take the preceding ray at its terminal
vertex. This is the continuation for the orientation whose bank is the
sector immediately after the starting ray. -/
@[expose] public def slitDartContinuation (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) : Perm (Edge × Bool) :=
  (slitDartReverse Edge).trans (vertexEdgeEndRotation vertex rotate).symm

/-- The continuation starts at the physical terminal endpoint. -/
public theorem slitDartContinuation_endpoint (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (d : Edge × Bool) :
    vertex (slitDartContinuation vertex rotate d) = vertex (slitDartReverse Edge d) := by
  let R := vertexEdgeEndRotation vertex rotate
  let e := slitDartReverse Edge d
  change vertex (R.symm e) = vertex e
  rw [← vertexEdgeEndRotation_endpoint vertex rotate (R.symm e)]
  exact congrArg vertex (R.apply_symm_apply e).symm |> Eq.symm

/-- A slit terminating at a one-ray vertex turns back along its other
bank. Its two occurrences remain different. -/
public theorem slitDartContinuation_terminal (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (d : Edge × Bool)
    (hTip : Subsingleton {g // vertex g = vertex (slitDartReverse Edge d)}) :
    slitDartContinuation vertex rotate d = slitDartReverse Edge d ∧
      slitDartContinuation vertex rotate d ≠ d := by
  let R := vertexEdgeEndRotation vertex rotate
  let e := slitDartReverse Edge d
  let : Subsingleton {g // vertex g = vertex e} := hTip
  have hr : R e = e := congrArg Subtype.val
    (Subsingleton.elim (rotate (vertex e) ⟨e,rfl⟩) ⟨e,rfl⟩)
  have hs : R.symm e = e := R.symm_apply_eq.mpr hr.symm
  refine ⟨hs,?_⟩
  change R.symm e ≠ d
  rw [hs]
  intro he
  have hb := congrArg Prod.snd he
  cases hd : d.2 <;> simp [e,slitDartReverse,hd] at hb

/-- If the same physical side has opposite phases at the two
endpoints, the oriented two-bank continuation agrees exactly with
the original four-flag chart-side continuation. -/
public theorem slitDartContinuation_readout (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (hPhase : ∀ d, after (slitDartReverse Edge d) = !(after d)) (d : Edge × Bool) :
    edgeSideSuccessor vertex rotate after (d,after d) =
      (slitDartContinuation vertex rotate d,after (slitDartContinuation vertex rotate d)) := by
  let e := slitDartReverse Edge d
  have hAfter : after d = !(after e) := by rw [hPhase d,Bool.not_not]
  change edgeSideCorner (vertexEdgeEndRotation vertex rotate) after (e,after d) = _
  rw [hAfter,edgeSideCorner_apply_before]
  rfl

/-- The named face's oriented banks are stable under continuation
whenever its actual adjacent sectors determine the same face. -/
public theorem slitDartContinuation_mem_iff (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (hPhase : ∀ d, after (slitDartReverse Edge d) = !(after d))
    (incident : Set (Edge × Bool))
    (hCorner : ∀ d, ((vertexEdgeEndRotation vertex rotate d).1,
      !(after (vertexEdgeEndRotation vertex rotate d))) ∈ incident ↔ (d.1,after d) ∈ incident)
    (d : Edge × Bool) :
    ((slitDartContinuation vertex rotate d).1,after (slitDartContinuation vertex rotate d)) ∈ incident ↔
      (d.1,after d) ∈ incident := by
  have h := edgeSideCorner_mem_iff_of_after (vertexEdgeEndRotation vertex rotate) after incident hCorner
    (edgeSideAcross Edge (d,after d))
  change (let g := edgeSideSuccessor vertex rotate after (d,after d)
    (g.1.1,g.2) ∈ incident ↔ (d.1,after d) ∈ incident) at h
  simpa only [slitDartContinuation_readout vertex rotate after hPhase] using h

/-- A directed edge uses the actual normalized material parametrization,
reversed exactly when it starts at the original final endpoint. -/
@[expose] public def slitDirectedEdgePath (path : Edge → I → X) (d : Edge × Bool) (t : I) : X :=
  path d.1 (if d.2 then unitInterval.symm t else t)

/-- The directed reversed interval describes the same physical arc
with the parameter reversed. -/
public theorem slitDirectedEdgePath_reverse (path : Edge → I → X) (d : Edge × Bool) (t : I) :
    slitDirectedEdgePath path (slitDartReverse Edge d) t =
      slitDirectedEdgePath path d (unitInterval.symm t) := by
  rcases d with ⟨d,b⟩
  cases b <;> simp [slitDirectedEdgePath,slitDartReverse,unitInterval.symm_symm]

/-- The two points above an interior point of a slit are distinct in
the cut-open boundary and have the same material projection. -/
public theorem slitBoundary_oppositeBanks_readout
    (next : Perm (Edge × Bool)) (path : Edge → I → X)
    (hEnd : ∀ d, slitDirectedEdgePath path d 1 = slitDirectedEdgePath path (next d) 0)
    (d : Edge × Bool) (t : I°) :
    let u : I := ⟨t.val,Ioo_subset_Icc_self t.property⟩
    let p := slitBoundaryPoint next (slitDartReverse Edge d) u
    let q := slitBoundaryPoint next d (unitInterval.symm u)
    p ≠ q ∧ slitBoundaryProjection next (slitDirectedEdgePath path) hEnd p =
      slitBoundaryProjection next (slitDirectedEdgePath path) hEnd q := by
  intro u p q
  refine ⟨?_,slitDirectedEdgePath_reverse path d u⟩
  intro h
  have hmem : (unitInterval.symm u : ℝ) ∈ I° := by
    change 0 < 1-t.val ∧ 1-t.val < 1
    exact ⟨sub_pos.mpr t.property.2,sub_lt_self _ t.property.1⟩
  let v : I° := ⟨(unitInterval.symm u).val,hmem⟩
  have he := (slitBoundaryPoint_interior_eq_iff next (slitDartReverse Edge d) d t v).mp h
  have hb := congrArg Prod.snd he.1
  rcases d with ⟨d,b⟩
  cases b <;> simp [slitDartReverse] at hb

/-- The endpoints of every material path agree at the prescribed
continuation, including the degree-one U-turn. -/
public theorem slitDirectedEdgePath_continue (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (path : Edge → I → X)
    (hStart : ∀ d, path d 0 = vertex (d,false))
    (hEnd : ∀ d, path d 1 = vertex (d,true)) (d : Edge × Bool) :
    slitDirectedEdgePath path d 1 =
      slitDirectedEdgePath path (slitDartContinuation vertex rotate d) 0 := by
  have hTail (d : Edge × Bool) : slitDirectedEdgePath path d 0 = vertex d := by
    rcases d with ⟨d,b⟩
    cases b <;> simp [slitDirectedEdgePath,hStart,hEnd,unitInterval.symm_zero]
  have hRev : slitDirectedEdgePath path d 1 =
      slitDirectedEdgePath path (slitDartReverse Edge d) 0 := by
    simpa only [unitInterval.symm_zero] using (slitDirectedEdgePath_reverse path d 0).symm
  exact hRev.trans ((hTail _).trans
    ((slitDartContinuation_endpoint vertex rotate d).symm.trans (hTail _).symm))

end DirectedBanks


section BoundaryCycles

/-- The actual occurrence cycle of each boundary point. This retains
the cycle label after gluing the successive interval endpoints. -/
@[expose] public noncomputable def slitBoundaryCycle (next : Perm D) :
    SlitBoundaryOccurrence next → EdgeSideOrbit next :=
  slitBoundaryProjection next (fun d _ ↦ edgeSideOrbitOf next d)
    (fun d ↦ (edgeSideOrbitOf_successor next d).symm)

@[simp] public theorem slitBoundaryCycle_point (next : Perm D) (d : D) (t : I) :
    slitBoundaryCycle next (slitBoundaryPoint next d t) = edgeSideOrbitOf next d := rfl

/-- The connected components of the actual occurrence space are the
cycle fibers. This assertion concerns the cut-open boundary itself;
the material image can have repeated corners or overlapping banks. -/
public theorem slitBoundary_connectedComponent_eq_cycle_fiber [TopologicalSpace D] [DiscreteTopology D]
    (next : Perm D) (x : SlitBoundaryOccurrence next) :
    connectedComponent x = {y | slitBoundaryCycle next y = slitBoundaryCycle next x} := by
  let _ : TopologicalSpace (EdgeSideOrbit next) := ⊥
  let _ : DiscreteTopology (EdgeSideOrbit next) := discreteTopology_bot _
  have hc : Continuous (slitBoundaryCycle next) :=
    continuous_slitBoundaryProjection _ _ _ (fun _ ↦ continuous_const)
  apply subset_antisymm
  · exact ((isClopen_discrete {slitBoundaryCycle next x}).preimage hc).connectedComponent_subset rfl
  · obtain ⟨⟨d,s⟩,rfl⟩ := Quotient.exists_rep x
    intro y hy
    obtain ⟨⟨e,t⟩,rfl⟩ := Quotient.exists_rep y
    have hCycleEq : edgeSideOrbitOf next d = edgeSideOrbitOf next e := hy.symm
    have hCycle : next.SameCycle d e := Quotient.exact hCycleEq
    have hArc (f : D) (u : I) :
        slitBoundaryPoint next f u ∈ connectedComponent (slitBoundaryCorner next f) := by
      have hConn := isConnected_range (continuous_slitBoundaryPoint next f)
      exact hConn.subset_connectedComponent (mem_range_self (0 : I)) (mem_range_self u)
    have hNext (f : D) :
        connectedComponent (slitBoundaryCorner next (next f)) =
        connectedComponent (slitBoundaryCorner next f) := by
      rw [connectedComponent_eq_iff_mem,← slitBoundaryPoint_end]
      exact hArc f 1
    let B : Set D := {f | slitBoundaryCorner next f ∈ connectedComponent (slitBoundaryCorner next d)}
    have hB : ∀ f : D, next f ∈ B ↔ f ∈ B := by
      intro f
      change slitBoundaryCorner next (next f) ∈ connectedComponent _ ↔
        slitBoundaryCorner next f ∈ connectedComponent _
      rw [← connectedComponent_eq_iff_mem,hNext,connectedComponent_eq_iff_mem]
    obtain ⟨k,hk⟩ := hCycle
    have he : e ∈ B := hk ▸ ((next.bijOn hB).perm_zpow k).mapsTo
      (show d ∈ B from mem_connectedComponent)
    have hEq : connectedComponent (slitBoundaryCorner next e) =
        connectedComponent (slitBoundaryPoint next d s) := by
      exact (connectedComponent_eq he).symm.trans (connectedComponent_eq (hArc d s))
    change slitBoundaryPoint next e t ∈ connectedComponent (slitBoundaryPoint next d s)
    rw [← hEq]
    exact hArc e t

/-- For a finite dart set each component of the occurrence boundary
has a finite positive cyclic interval presentation. -/
public theorem exists_slitBoundary_finite_cycle [Finite D] (next : Perm D)
    (c : EdgeSideOrbit next) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : Fin n ≃ {d // edgeSideOrbitOf next d = c},
      (∀ i, (f (finRotate n i)).val = next (f i).val) ∧
      (∀ i, slitBoundaryPoint next (f i).val 1 = slitBoundaryCorner next (f (finRotate n i)).val) ∧
      {y | slitBoundaryCycle next y = c} = ⋃ i, range (slitBoundaryPoint next (f i).val) := by
  obtain ⟨n,hn,f,hf⟩ := exists_finite_closed_edgeSideOrbit next c
  refine ⟨n,hn,f,hf,fun i ↦ (slitBoundaryPoint_end next _).trans (congrArg (slitBoundaryCorner next) (hf i).symm),?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep y
    have hd : edgeSideOrbitOf next d = c := hy
    obtain ⟨i,hi⟩ := f.surjective ⟨d,hd⟩
    have hi' : (f i).val = d := congrArg Subtype.val hi
    exact mem_iUnion.mpr ⟨i,t,by rw [hi']; rfl⟩
  · intro hy
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hy
    exact (f i).property

end BoundaryCycles


section MaterialBoundary

variable {Edge : Type*}

/-- The chosen orientation visits each incident physical bank with
one directed endpoint label. -/
public abbrev SlitFaceDart (after : Edge × Bool → Bool) (incident : Set (Edge × Bool)) :=
  {d : Edge × Bool // (d.1,after d) ∈ incident}

/-- Restrict the canonical directed continuation to the banks of one
actual face, using invariance of its local sector incidence. -/
@[expose] public def slitFaceContinuation (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (hPhase : ∀ d, after (slitDartReverse Edge d) = !(after d))
    (incident : Set (Edge × Bool))
    (hCorner : ∀ d, ((vertexEdgeEndRotation vertex rotate d).1,
      !(after (vertexEdgeEndRotation vertex rotate d))) ∈ incident ↔ (d.1,after d) ∈ incident) :
    Perm (SlitFaceDart after incident) :=
  (slitDartContinuation vertex rotate).subtypePerm
    (slitDartContinuation_mem_iff vertex rotate after hPhase incident hCorner)

/-- The whole closed material edge lies in the closure of the actual
bank if its open arc lies there. Continuity supplies both endpoints. -/
public theorem slit_closed_arc_subset_bank_closure [TopologicalSpace X]
    (arc : I → X) (hC : Continuous arc) (bank : Set X)
    (hOpen : ∀ t : I°, arc ⟨t.val,Ioo_subset_Icc_self t.property⟩ ∈ closure bank) :
    range arc ⊆ closure bank := by
  let E : I° → I := Set.inclusion Ioo_subset_Icc_self
  have hD : DenseRange E :=
    (denseRange_inclusion_iff Ioo_subset_Icc_self).mpr
      (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  rintro _ ⟨t,rfl⟩
  have hR : range E ⊆ arc ⁻¹' closure bank := by
    rintro _ ⟨u,rfl⟩
    exact hOpen u
  exact closure_minimal hR (isClosed_closure.preimage hC) (hD t)

/-- Actual embedded material edges, their endpoint incidences and a
geometric bank order yield the cut-open occurrence boundary. Its
material projection is continuous and each individual occurrence is
embedded in the boundary. Both endpoint copies are retained according
to continuation, even when different visits project to one vertex. -/
public theorem exists_slitFaceBoundary_of_embeddedPaths
    [TopologicalSpace X] (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (hPhase : ∀ d, after (slitDartReverse Edge d) = !(after d))
    (incident : Set (Edge × Bool))
    (hCorner : ∀ d, ((vertexEdgeEndRotation vertex rotate d).1,
      !(after (vertexEdgeEndRotation vertex rotate d))) ∈ incident ↔ (d.1,after d) ∈ incident)
    (path : Edge → I → X) (hArc : ∀ d, IsEmbedding (path d))
    (hStart : ∀ d, path d 0 = vertex (d,false)) (hEnd : ∀ d, path d 1 = vertex (d,true))
    (bank : Edge → Bool → Set X)
    (hBank : ∀ d s, (d,s) ∈ incident → ∀ t : I°,
      path d ⟨t.val,Ioo_subset_Icc_self t.property⟩ ∈ closure (bank d s)) :
    let A := SlitFaceDart after incident
    letI : TopologicalSpace A := ⊥
    let next := slitFaceContinuation vertex rotate after hPhase incident hCorner
    ∃ proj : SlitBoundaryOccurrence next → X,
      Continuous proj ∧
      (∀ (d : A) (t : I), proj (slitBoundaryPoint next d t) = slitDirectedEdgePath path d.val t) ∧
      (∀ d : A, IsEmbedding (slitBoundaryPoint next d)) ∧
      ∀ d : A, range (proj ∘ slitBoundaryPoint next d) ⊆ closure (bank d.val.1 (after d.val)) := by
  intro A next
  let _ : TopologicalSpace (SlitFaceDart after incident) := ⊥
  let _ : DiscreteTopology (SlitFaceDart after incident) := discreteTopology_bot _
  let paths (d : A) : I → X := slitDirectedEdgePath path d.val
  have hPaths (d : A) : IsEmbedding (paths d) := by
    rcases d with ⟨⟨d,s⟩,hs⟩
    cases s
    · exact hArc d
    · exact (hArc d).comp unitInterval.symmHomeomorph.isEmbedding
  have hCont : ∀ d : A, Continuous (paths d) := fun d ↦ (hPaths d).continuous
  have hNext (d : A) : paths d 1 = paths (next d) 0 :=
    slitDirectedEdgePath_continue vertex rotate path hStart hEnd d.val
  let proj := slitBoundaryProjection next paths hNext
  have hProj : Continuous proj := continuous_slitBoundaryProjection next paths hNext hCont
  refine ⟨proj,hProj,fun _ _ ↦ rfl,?_,?_⟩
  · intro d
    exact IsEmbedding.of_comp (continuous_slitBoundaryPoint next d) hProj (hPaths d)
  · intro d
    rintro _ ⟨t,rfl⟩
    let u : I := if d.val.2 then unitInterval.symm t else t
    change path d.val.1 u ∈ _
    exact slit_closed_arc_subset_bank_closure (path d.val.1) (hArc d.val.1).continuous
      (bank d.val.1 (after d.val)) (hBank d.val.1 (after d.val) d.property) (mem_range_self u)

end MaterialBoundary

end LeanGeometry.Ilmanen1995
