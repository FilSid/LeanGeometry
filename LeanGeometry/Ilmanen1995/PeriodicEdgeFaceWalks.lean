module

public import LeanGeometry.Ilmanen1995.PeriodicCurveGraph
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Sum

/-! # Finite face walks of periodic material graphs

An edge endpoint carries a physical side of the edge. Crossing the edge
preserves that side and changes its endpoint. At a vertex a corner pairs
two adjacent side flags in the local cyclic order. Their composition walks
from side to side through the graph.

The orbit decomposition keeps occurrences of a side flag separate from the
material vertices visited by the walk. For a complementary face, the
geometric input is the same-sector incidence equivalence at each corner.
-/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set

/-- An edge is labelled independently of its endpoints. The two Boolean
coordinates give its endpoint and its physical side respectively. -/
public abbrev PeriodicEdgeSide (Edge : Type*) := (Edge × Bool) × Bool

/-- False is the initial endpoint and true is the final endpoint of the
edge supplied by a periodic curve subdivision. -/
@[expose] public def periodicEdgeEndpoint {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ)
    (e : (Σ i, Fin (n i)) × Bool) : X :=
  γ e.1.1 (if e.2 then p e.1.1 e.1.2.succ else p e.1.1 e.1.2.castSucc)

/-- Opposite endpoints of the same physical side of a material edge. -/
@[expose] public def edgeSideAcross (Edge : Type*) : Perm (PeriodicEdgeSide Edge) where
  toFun x := ((x.1.1, !x.1.2), x.2)
  invFun x := ((x.1.1, !x.1.2), x.2)
  left_inv := by rintro ⟨⟨e, i⟩, b⟩; cases i <;> rfl
  right_inv := by rintro ⟨⟨e, i⟩, b⟩; cases i <;> rfl

/-- Rotations on the individual material vertex fibers give a single
permutation of the endpoints, even if the whole material type is infinite. -/
@[expose] public def vertexEdgeEndRotation {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) : Perm (Edge × Bool) :=
  ((Equiv.sigmaFiberEquiv vertex).symm.trans (Equiv.sigmaCongrRight rotate)).trans
    (Equiv.sigmaFiberEquiv vertex)

/-- An ordered listing of all endpoint rays at each vertex induces its
rotation by advancing one index modulo the length of that local list. -/
@[expose] public def vertexRotationOfCyclicOrder {Edge X : Type*} (vertex : Edge × Bool → X)
    (n : X → ℕ) (order : ∀ x, Fin (n x) ≃ {d // vertex d = x}) (x : X) :
    Perm {d // vertex d = x} :=
  ((order x).symm.trans (finRotate (n x))).trans (order x)

/-- A corner turn never changes its material vertex. -/
public theorem vertexEdgeEndRotation_endpoint {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (d : Edge × Bool) :
    vertex (vertexEdgeEndRotation vertex rotate d) = vertex d :=
  (rotate (vertex d) ⟨d, rfl⟩).property

private def edgeSidePhase {Edge : Type*} (after : Edge × Bool → Bool) :
    Perm (PeriodicEdgeSide Edge) where
  toFun x := (x.1, decide (x.2 = after x.1))
  invFun x := (x.1, if x.2 then after x.1 else !(after x.1))
  left_inv := by rintro ⟨e, s⟩; cases s <;> cases h : after e <;> simp [h]
  right_inv := by rintro ⟨e, s⟩; cases s <;> cases h : after e <;> simp [h]

private def phasedEdgeSideCorner {Edge : Type*} (turn : Perm (Edge × Bool)) :
    Perm (PeriodicEdgeSide Edge) where
  toFun x := if x.2 then (turn x.1, false) else (turn.symm x.1, true)
  invFun x := if x.2 then (turn x.1, false) else (turn.symm x.1, true)
  left_inv := by rintro ⟨e, s⟩; cases s <;> simp
  right_inv := by rintro ⟨e, s⟩; cases s <;> simp

/-- The corner after an outgoing edge endpoint is the corner before the
next endpoint in its vertex order. The physical side designated as after
the ray can vary from endpoint to endpoint. -/
public def edgeSideCorner {Edge : Type*} (turn : Perm (Edge × Bool))
    (after : Edge × Bool → Bool) : Perm (PeriodicEdgeSide Edge) :=
  ((edgeSidePhase after).trans (phasedEdgeSideCorner turn)).trans (edgeSidePhase after).symm

/-- In the corner immediately after an endpoint ray, the other endpoint ray
is its local successor, with the opposite chart phase. -/
public theorem edgeSideCorner_apply_after {Edge : Type*} (turn : Perm (Edge × Bool))
    (after : Edge × Bool → Bool) (d : Edge × Bool) :
    edgeSideCorner turn after (d, after d) = (turn d, !(after (turn d))) := by
  simp [edgeSideCorner, edgeSidePhase, phasedEdgeSideCorner]

/-- In the corner immediately before an endpoint ray, the other endpoint
ray is its local predecessor, with the opposite chart phase. -/
public theorem edgeSideCorner_apply_before {Edge : Type*} (turn : Perm (Edge × Bool))
    (after : Edge × Bool → Bool) (d : Edge × Bool) :
    edgeSideCorner turn after (d, !(after d)) = (turn.symm d, after (turn.symm d)) := by
  cases h : after d <;> simp [edgeSideCorner, edgeSidePhase, phasedEdgeSideCorner, h]

/-- Incidence needs to be checked only for the sector after each ray. The
same adjacent sector accounts for the predecessor case, with the corner
pair interchanged. -/
public theorem edgeSideCorner_mem_iff_of_after {Edge : Type*} (turn : Perm (Edge × Bool))
    (after : Edge × Bool → Bool) (incident : Set (Edge × Bool))
    (hAfter : ∀ d, ((turn d).1, !(after (turn d))) ∈ incident ↔ (d.1, after d) ∈ incident)
    (f : PeriodicEdgeSide Edge) :
    let g := edgeSideCorner turn after f
    (g.1.1, g.2) ∈ incident ↔ (f.1.1, f.2) ∈ incident := by
  obtain ⟨d, s⟩ := f
  dsimp only
  by_cases hs : s = after d
  · rw [hs, edgeSideCorner_apply_after]
    exact hAfter d
  · rw [Bool.eq_not_of_ne hs, edgeSideCorner_apply_before]
    simpa only [apply_symm_apply] using (hAfter (turn.symm d)).symm

private theorem across_involutive (Edge : Type*) :
    Involutive (edgeSideAcross Edge) :=
  (edgeSideAcross Edge).left_inv

private theorem across_ne {Edge : Type*} (f : PeriodicEdgeSide Edge) :
    edgeSideAcross Edge f ≠ f := by
  intro h
  have hEndpoint := congrArg (fun x : PeriodicEdgeSide Edge ↦ x.1.2) h
  cases hf : f.1.2 <;> simp [edgeSideAcross, hf] at hEndpoint

private theorem corner_involutive {Edge : Type*} (turn : Perm (Edge × Bool))
    (after : Edge × Bool → Bool) : Involutive (edgeSideCorner turn after) := by
  rintro ⟨d, s⟩
  by_cases hs : s = after d
  · rw [hs, edgeSideCorner_apply_after, edgeSideCorner_apply_before, symm_apply_apply]
  · rw [Bool.eq_not_of_ne hs, edgeSideCorner_apply_before, edgeSideCorner_apply_after,
      apply_symm_apply]

private theorem corner_ne {Edge : Type*} (turn : Perm (Edge × Bool))
    (after : Edge × Bool → Bool) (f : PeriodicEdgeSide Edge) :
    edgeSideCorner turn after f ≠ f := by
  rcases f with ⟨d, s⟩
  by_cases hs : s = after d
  · rw [hs, edgeSideCorner_apply_after]
    intro h
    have hd : turn d = d := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change (!(after (turn d))) = after d at hb
    rw [hd] at hb
    cases h : after d <;> simp [h] at hb
  · rw [Bool.eq_not_of_ne hs, edgeSideCorner_apply_before]
    intro h
    have hd : turn.symm d = d := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change after (turn.symm d) = !(after d) at hb
    rw [hd] at hb
    cases h : after d <;> simp [h] at hb

/-- One step follows the physical side across an edge and then takes the
corner incident to it at its destination vertex. -/
@[expose] public def edgeSideSuccessor {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool) :
    Perm (PeriodicEdgeSide Edge) :=
  (edgeSideAcross Edge).trans (edgeSideCorner (vertexEdgeEndRotation vertex rotate) after)

/-- The next edge side begins at the actual material endpoint reached by
the current edge side. -/
public theorem edgeSideSuccessor_endpoint {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (f : PeriodicEdgeSide Edge) :
    vertex ((edgeSideSuccessor vertex rotate after f).1) =
      vertex ((edgeSideAcross Edge f).1) := by
  let d := (edgeSideAcross Edge f).1
  let s := (edgeSideAcross Edge f).2
  let t := vertexEdgeEndRotation vertex rotate
  change vertex ((edgeSideCorner t after (d, s)).1) = vertex d
  have ht (g : Edge × Bool) : vertex (t g) = vertex g :=
    vertexEdgeEndRotation_endpoint vertex rotate g
  have hts : vertex (t.symm d) = vertex d := by rw [← ht (t.symm d), apply_symm_apply]
  by_cases hs : s = after d
  · rw [hs, edgeSideCorner_apply_after]
    exact ht d
  · have hs' : s = !(after d) := Bool.eq_not_of_ne hs
    rw [hs', edgeSideCorner_apply_before]
    exact hts

/-- The cyclic walk classes partition the side flags. Fixed flags are
retained as singleton orbits. -/
public abbrev EdgeSideOrbit {A : Type*} (p : Perm A) :=
  Quotient (Perm.SameCycle.setoid p)

/-- The class of a particular flag in the face-walk permutation. -/
@[expose] public def edgeSideOrbitOf {A : Type*} (p : Perm A) (f : A) : EdgeSideOrbit p :=
  Quotient.mk _ f

@[simp] public theorem edgeSideOrbitOf_successor {A : Type*} (p : Perm A) (f : A) :
    edgeSideOrbitOf p (p f) = edgeSideOrbitOf p f :=
  Quotient.sound (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _))

/-- Every flag occurs in exactly one class of the permutation. The
dependent sum keeps the multiplicities of material visits. -/
@[expose] public def edgeSidesEquivOrbitFibers {A : Type*} (p : Perm A) :
    A ≃ Σ c : EdgeSideOrbit p, {f // edgeSideOrbitOf p f = c} :=
  (Equiv.sigmaFiberEquiv (edgeSideOrbitOf p)).symm

private theorem isCycleOn_orbitFiber {A : Type*} (p : Perm A) (c : EdgeSideOrbit p) :
    p.IsCycleOn {x | edgeSideOrbitOf p x = c} := by
  refine ⟨p.bijOn (fun x ↦ by simp), ?_⟩
  intro x hx y hy
  exact Quotient.exact (hx.trans hy.symm)

/-- Each orbit can be enumerated without repetitions as a positive finite
cycle. The cyclic successor is respected even across the last index. -/
public theorem exists_finite_closed_edgeSideOrbit {A : Type*} [Finite A] (p : Perm A)
    (c : EdgeSideOrbit p) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Fin n ≃ {f // edgeSideOrbitOf p f = c},
      ∀ i, (e (finRotate n i)).val = p (e i).val := by
  classical
  have hOrbit := isCycleOn_orbitFiber p c
  obtain ⟨a, ha⟩ : ∃ a, edgeSideOrbitOf p a = c := Quotient.exists_rep c
  let s : Set A := {f | edgeSideOrbitOf p f = c}
  have hf : s.Finite := Set.toFinite s
  let t := hf.toFinset
  have ht : (t : Set A) = s := hf.coe_toFinset
  have ha' : a ∈ t := show a ∈ (t : Set A) by rw [ht]; exact ha
  have hc : p.IsCycleOn (t : Set A) := ht.symm ▸ hOrbit
  let g (i : Fin t.card) : {f // edgeSideOrbitOf p f = c} :=
    ⟨(p ^ (i : ℕ)) a, hOrbit.1.mapsTo.perm_pow _ ha⟩
  have hg : Bijective g := by
    constructor
    · intro i j h
      exact Fin.ext (hc.injOn_pow_apply ha' i.isLt j.isLt (congrArg Subtype.val h))
    · intro y
      obtain ⟨k, hk, hky⟩ := hc.exists_pow_eq ha' (show y.val ∈ (t : Set A) by rw [ht]; exact y.property)
      exact ⟨⟨k, hk⟩, Subtype.ext hky⟩
  have hpos := Finset.card_pos.mpr ⟨a, ha'⟩
  refine ⟨t.card, hpos, Equiv.ofBijective g hg, ?_⟩
  intro i
  change (p ^ ((finRotate t.card i) : ℕ)) a = p ((p ^ (i : ℕ)) a)
  have hnext : p ((p ^ (i : ℕ)) a) = (p ^ ((i : ℕ) + 1)) a := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  rw [hnext]
  have hcycle := hc.pow_card_apply ha'
  generalize t.card = k at i hcycle ⊢
  cases k with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last m
    · rw [ite_eq_left hi, hi, Fin.val_last, hcycle, pow_zero]
      rfl
    · rw [ite_eq_right hi]

private theorem conjugate_mul_eq_inv_of_involutive {A : Type*} (a b : Perm A)
    (ha : Involutive a) (hb : Involutive b) :
    a * (b * a) * a⁻¹ = (b * a)⁻¹ := by
  have ha' : a⁻¹ = a := Function.Involutive.symm_eq_self_of_involutive a ha
  have hb' : b⁻¹ = b := Function.Involutive.symm_eq_self_of_involutive b hb
  calc
    _ = a * b := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = _ := by rw [mul_inv_rev, ha', hb']

private theorem involutive_zpow_comm {A : Type*} (a p : Perm A)
    (hConj : a * p * a⁻¹ = p⁻¹) (k : ℤ) (x : A) :
    a ((p ^ k) x) = (p ^ (-k)) (a x) := by
  have h : a * p ^ k = p ^ (-k) * a := calc
    _ = (a * (p ^ k) * a⁻¹) * a := by simp [mul_assoc]
    _ = (a * p * a⁻¹) ^ k * a := by rw [conj_zpow]
    _ = _ := by rw [hConj, inv_zpow, zpow_neg]
  exact congrArg (fun q : Perm A ↦ q x) h

/-- Switching to the far endpoint of the same physical side reverses the
direction of the walk. -/
public theorem edgeSideSuccessor_reverse {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (k : ℤ) (f : PeriodicEdgeSide Edge) :
    let successor := edgeSideSuccessor vertex rotate after
    edgeSideAcross Edge ((successor ^ k) f) =
      (successor ^ (-k)) (edgeSideAcross Edge f) :=
  involutive_zpow_comm _ _
    (conjugate_mul_eq_inv_of_involutive _ _ (across_involutive Edge)
      (corner_involutive (vertexEdgeEndRotation vertex rotate) after)) k f

/-- The two directions lie in different flag orbits. In particular a walk
whose projection retraces a material edge still retains the distinction
between directed occurrences. -/
public theorem edgeSideOrbitOf_across_ne {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (f : PeriodicEdgeSide Edge) :
    let successor := edgeSideSuccessor vertex rotate after
    edgeSideOrbitOf successor f ≠ edgeSideOrbitOf successor (edgeSideAcross Edge f) := by
  let p := edgeSideSuccessor vertex rotate after
  let a := edgeSideAcross Edge
  change edgeSideOrbitOf p f ≠ edgeSideOrbitOf p (a f)
  intro h
  obtain ⟨k, hk⟩ : p.SameCycle f (a f) := Quotient.exact h
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' k
  · have h : a ((p ^ m) f) = (p ^ m) f := by
      rw [edgeSideSuccessor_reverse vertex rotate after]
      rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    exact across_ne _ h
  · have h : a ((p ^ m) f) = p ((p ^ m) f) := by
      rw [edgeSideSuccessor_reverse vertex rotate after]
      rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add]
      rw [show -m + k = 1 + m by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact corner_ne _ _ _ h.symm

/-- There are only finitely many walk classes when the edge flags are finite. -/
public theorem finite_edgeSideOrbit {A : Type*} [Finite A] (p : Perm A) :
    Finite (EdgeSideOrbit p) :=
  Finite.of_surjective (edgeSideOrbitOf p) Quotient.exists_rep

/-- The flags incident on a fixed complementary face can be grouped using an
incidence predicate on physical edge sides. Once the incidence is preserved
by the vertex corners, it is constant along each complete orbit. -/
public theorem edgeSideOrbit_mem_iff {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (incident : Set (Edge × Bool))
    (hCorner : ∀ f,
      let g := edgeSideCorner (vertexEdgeEndRotation vertex rotate) after f
      (g.1.1, g.2) ∈ incident ↔ (f.1.1, f.2) ∈ incident)
    {a b : PeriodicEdgeSide Edge}
    (hOrbit : edgeSideOrbitOf (edgeSideSuccessor vertex rotate after) a =
      edgeSideOrbitOf (edgeSideSuccessor vertex rotate after) b) :
    (a.1.1, a.2) ∈ incident ↔ (b.1.1, b.2) ∈ incident := by
  let p := edgeSideSuccessor vertex rotate after
  let A : Set (PeriodicEdgeSide Edge) := {f | (f.1.1, f.2) ∈ incident}
  have hp : ∀ f, p f ∈ A ↔ f ∈ A := fun f ↦ hCorner (edgeSideAcross Edge f)
  have hBij := p.bijOn hp
  have hCycle : p.SameCycle a b := Quotient.exact hOrbit
  obtain ⟨k, rfl⟩ := hCycle
  have hk := hBij.perm_zpow k
  refine ⟨fun ha ↦ hk.mapsTo ha, ?_⟩
  intro ha
  obtain ⟨f, hf, hfa⟩ := hk.surjOn ha
  rwa [(p ^ k).injective hfa] at hf

/-- Every flag incident on a face is assigned to exactly one incident walk
class, with the whole flag class retained. A face may contribute several
classes, and the projection to material points can identify visits. -/
@[expose] public def edgeSideFaceEquivOrbitFibers {Edge X : Type*} (vertex : Edge × Bool → X)
    (rotate : ∀ x, Perm {d // vertex d = x}) (after : Edge × Bool → Bool)
    (incident : Set (Edge × Bool))
    (hCorner : ∀ f,
      let g := edgeSideCorner (vertexEdgeEndRotation vertex rotate) after f
      (g.1.1, g.2) ∈ incident ↔ (f.1.1, f.2) ∈ incident) :
    let p := edgeSideSuccessor vertex rotate after
    {f : PeriodicEdgeSide Edge // (f.1.1, f.2) ∈ incident} ≃
      Σ c : {c : EdgeSideOrbit p // ∃ f : PeriodicEdgeSide Edge,
        edgeSideOrbitOf p f = c ∧ (f.1.1, f.2) ∈ incident},
        {f // edgeSideOrbitOf p f = c.val} := by
  let p := edgeSideSuccessor vertex rotate after
  refine
    { toFun := fun f ↦ ⟨⟨edgeSideOrbitOf p f, f, rfl, f.property⟩, f, rfl⟩
      invFun := fun x ↦ ⟨x.2, ?_⟩
      left_inv := fun _ ↦ rfl
      right_inv := ?_ }
  · obtain ⟨f, hf, hInc⟩ := x.1.property
    exact (edgeSideOrbit_mem_iff vertex rotate after incident hCorner
      (x.2.property.trans hf.symm)).mpr hInc
  · rintro ⟨⟨c, hc⟩, ⟨f, hf⟩⟩
    change edgeSideOrbitOf p f = c at hf
    subst c
    rfl

/-- A periodic graph walk is a closed sequence of endpoint and physical-side
flags. Adjacent steps meet at the actual material endpoints of the R9 edges,
including the last step back to the first. Its incident flags can run more
than once over a material edge or through a material vertex. -/
public theorem exists_finite_closed_periodic_edgeSideOrbit {ι X : Type*} [Finite ι]
    {n : ι → ℕ} (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ)
    (rotate : ∀ x, Perm {d // periodicEdgeEndpoint γ p d = x})
    (after : (Σ i, Fin (n i)) × Bool → Bool)
    (c : EdgeSideOrbit (edgeSideSuccessor (periodicEdgeEndpoint γ p) rotate after)) :
    let vertex := periodicEdgeEndpoint γ p
    let successor := edgeSideSuccessor vertex rotate after
    ∃ k : ℕ, 0 < k ∧ ∃ e : Fin k ≃ {f // edgeSideOrbitOf successor f = c},
      ∀ i, (e (finRotate k i)).val = successor (e i).val ∧
        vertex (e (finRotate k i)).val.1 =
          vertex (edgeSideAcross (Σ j, Fin (n j)) (e i).val).1 := by
  dsimp only
  obtain ⟨k, hk, e, he⟩ :=
    exists_finite_closed_edgeSideOrbit (edgeSideSuccessor (periodicEdgeEndpoint γ p) rotate after) c
  refine ⟨k, hk, e, fun i ↦ ⟨he i, ?_⟩⟩
  rw [he i]
  exact edgeSideSuccessor_endpoint (periodicEdgeEndpoint γ p) rotate after (e i).val

end LeanGeometry.Ilmanen1995
