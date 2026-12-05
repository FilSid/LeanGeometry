module

public import LeanGeometry.Ilmanen1995.CompactSurfaceGenus
public import LeanGeometry.Ilmanen1995.GluedComponents
public import LeanGeometry.Ilmanen1995.ClosedTriangulatedEuler
import Mathlib.Tactic.Ring

/-! # The actual two halves of a compact material regular cut -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Manifold Topology

universe u
local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {n : ℕ∞ω}

private def subsurfaceBoundaryHomeomorph
    (S : CompactSmoothSubsurface M n) {K : Set M}
    (hKS : K ⊆ S.carrier) (hB : ∀ p : S.carrier, p ∈ S.boundary ↔ p.val ∈ K) :
    S.boundary ≃ₜ K where
  toFun p := ⟨p.val.val, (hB p.val).mp p.property⟩
  invFun p := ⟨⟨p.val, hKS p.property⟩, (hB _).mpr p.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A compact closed regular sublevel has a smooth material boundary
given by the exact level, even when the ambient material is noncompact. -/
public theorem exists_compactSmoothSubsurface_of_isCompact_regular_sublevel
    [IsManifold IP n M] (hn : n ≠ 0)
    {f : M → ℝ} (hf : ContMDiff IP IR n f) {r : ℝ}
    (hK : IsCompact {x | f x ≤ r})
    (hreg : ∀ x, f x = r → mvfderiv IP f x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M n,
      P.carrier = {x | f x ≤ r} ∧
        ∀ p : P.carrier, p ∈ P.boundary ↔ f p.val = r := by
  let S := {x ∈ (univ : Set M) | f x ≤ r}
  let L := {x ∈ (univ : Set M) | f x = r}
  have hS : S = {x | f x ≤ r} := by ext x; simp [S]
  have hScompact : IsCompact S :=
    hS.symm ▸ hK
  obtain ⟨A, hAM, hAi, hAb⟩ := exists_isManifold_regular_sublevel hn isOpen_univ
    hf.contMDiffOn (fun x _ hx ↦ hreg x hx)
  let := A
  obtain ⟨C, _, _, _⟩ := exists_isManifold_regular_level hn isOpen_univ
    hf.contMDiffOn (fun x _ hx ↦ hreg x hx)
  let := C
  let h : ((𝓡∂ 2).boundary S) ≃ₜ L :=
    { toFun := fun p ↦ ⟨p.val.val, mem_univ _, (hAb p.val).mp p.property⟩
      invFun := fun p ↦ ⟨⟨p.val, mem_univ _, p.property.2.le⟩, (hAb _).mpr p.property.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace ℝ L
  have hLC : LocallyConnectedSpace ((𝓡∂ 2).boundary S) := h.locallyConnectedSpace
  exact ⟨⟨S, hScompact, A, hAM, hAi, hLC⟩, hS, hAb⟩

/-- On a compact material surface the closed regular sublevel is a compact
smooth subsurface. Its boundary identifies pointwise with the actual level. -/
public theorem exists_compactSmoothSubsurface_of_regular_sublevel
    [CompactSpace M] [IsManifold IP n M] (hn : n ≠ 0)
    {f : M → ℝ} (hf : ContMDiff IP IR n f) {r : ℝ}
    (hreg : ∀ x, f x = r → mvfderiv IP f x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M n,
      P.carrier = {x | f x ≤ r} ∧
        ∀ p : P.carrier, p ∈ P.boundary ↔ f p.val = r :=
  exists_compactSmoothSubsurface_of_isCompact_regular_sublevel hn hf
    (isClosed_le hf.continuous continuous_const).isCompact hreg

/-- The material band between two distinct regular levels is itself a compact
smooth subsurface whenever the upper closed sublevel is compact. Its actual
boundary consists of exactly the two material levels. -/
public theorem exists_compactSmoothSubsurface_of_regular_band
    [IsManifold IP n M] (hn : n ≠ 0)
    {f : M → ℝ} (hf : ContMDiff IP IR n f) {a b : ℝ} (hab : a < b)
    (hK : IsCompact {x | f x ≤ b})
    (hreg : ∀ x, f x = a ∨ f x = b → mvfderiv IP f x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M n,
      P.carrier = {x | a ≤ f x ∧ f x ≤ b} ∧
        ∀ p : P.carrier, p ∈ P.boundary ↔ f p.val = a ∨ f p.val = b := by
  let g (t : ℝ) := (t - a) * (t - b)
  have hg : ContDiff ℝ n g :=
    (contDiff_id.sub contDiff_const).mul (contDiff_id.sub contDiff_const)
  let F := g ∘ f
  have hF : ContMDiff IP IR n F := hg.contMDiff.comp hf
  have hL (x : M) : F x = 0 ↔ f x = a ∨ f x = b := by
    change (f x - a) * (f x - b) = 0 ↔ _
    simp only [mul_eq_zero, sub_eq_zero]
  have hsub (x : M) : F x ≤ 0 ↔ a ≤ f x ∧ f x ≤ b :=
    sub_mul_sub_nonpos_iff (f x) hab.le
  have hFK : IsCompact {x | F x ≤ 0} :=
    hK.of_isClosed_subset (isClosed_le hF.continuous continuous_const)
      (fun x hx ↦ ((hsub x).mp hx).2)
  have hg' (t : ℝ) : HasDerivAt g (t - b + (t - a)) t := by
    convert ((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const b) using 1
    · rfl
    · simp
  have hFreg (x : M) (hx : F x = 0) : mvfderiv IP F x ≠ 0 := by
    have hloc := (hL x).mp hx
    obtain ⟨v, hv⟩ : ∃ v, mvfderiv IP f x v ≠ 0 := by
      by_contra! he
      exact hreg x hloc (ContinuousLinearMap.ext fun v ↦ he v)
    intro hz
    have hd := mvfderiv_comp_apply x
      (hg.contMDiff.contMDiffAt.mdifferentiableAt hn) ((hf x).mdifferentiableAt hn) v
    change mvfderiv IP F x v =
      mvfderiv IR g (f x) (mvfderiv IP f x v) at hd
    rw [hz, zero_apply, mvfderiv_eq_fderiv] at hd
    have hMul (w : ℝ) : fderiv ℝ g (f x) w = w * deriv g (f x) := by
      change fderiv ℝ g (f x) w = w • deriv g (f x)
      rw [← fderiv_apply_one_eq_deriv, ← map_smul]
      simp [smul_eq_mul]
    change 0 = fderiv ℝ g (f x) (mvfderiv IP f x v) at hd
    rw [hMul, (hg' (f x)).deriv] at hd
    rcases hloc with h | h
    · rw [h, sub_self, add_zero] at hd
      exact (mul_ne_zero hv (sub_ne_zero.mpr hab.ne)) hd.symm
    · rw [h, sub_self, zero_add] at hd
      exact (mul_ne_zero hv (sub_ne_zero.mpr hab.ne.symm)) hd.symm
  obtain ⟨P, hP, hB⟩ :=
    exists_compactSmoothSubsurface_of_isCompact_regular_sublevel hn hF hFK hFreg
  exact ⟨P, hP.trans (Set.ext hsub), fun p ↦ (hB p).trans (hL p.val)⟩

/-- Taking the scalar and its negative constructs the actual opposite halves
of a regular cut, including empty boundary and disconnected ambient cases.
Both boundary spaces map by the material inclusion onto the common seam. -/
public theorem exists_compactSmoothSubsurfaces_of_regular_cut
    [CompactSpace M] [IsManifold IP n M] (hn : n ≠ 0)
    {f : M → ℝ} (hf : ContMDiff IP IR n f) {r : ℝ}
    (hreg : ∀ x, f x = r → mvfderiv IP f x ≠ 0) :
    ∃ P Q : CompactSmoothSubsurface M n,
      P.carrier = {x | f x ≤ r} ∧ Q.carrier = {x | r ≤ f x} ∧
      P.carrier ∪ Q.carrier = univ ∧
      P.carrier ∩ Q.carrier = {x | f x = r} ∧
      ∃ (eP : P.boundary ≃ₜ ↥(P.carrier ∩ Q.carrier))
        (eQ : Q.boundary ≃ₜ ↥(P.carrier ∩ Q.carrier)),
        (∀ p : P.boundary, (eP p).val = p.val.val) ∧
        ∀ q : Q.boundary, (eQ q).val = q.val.val := by
  have hregNeg (x : M) (hx : -f x = -r) :
      mvfderiv IP (fun x ↦ -f x) x ≠ 0 := by
    change mvfderiv IP (-f) x ≠ 0
    rw [mvfderiv_neg]
    exact neg_ne_zero.mpr (hreg x (neg_inj.mp hx))
  obtain ⟨P, hP, hBP⟩ := exists_compactSmoothSubsurface_of_regular_sublevel hn hf hreg
  have hfn : ContMDiff IP IR n (fun x ↦ -f x) := contDiff_neg.contMDiff.comp hf
  obtain ⟨Q, hQ₀, hBQ₀⟩ := exists_compactSmoothSubsurface_of_regular_sublevel hn hfn hregNeg
  have hQ : Q.carrier = {x | r ≤ f x} := by
    rw [hQ₀]
    ext x
    exact neg_le_neg_iff
  have hBQi (q : Q.carrier) : q ∈ Q.boundary ↔ f q.val = r := (hBQ₀ q).trans neg_inj
  have hcover : P.carrier ∪ Q.carrier = univ := by
    rw [hP, hQ]
    exact eq_univ_of_forall fun x ↦ le_total (f x) r
  have hL : P.carrier ∩ Q.carrier = {x | f x = r} := by
    rw [hP, hQ]
    ext x
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
  let eP := subsurfaceBoundaryHomeomorph P (K := P.carrier ∩ Q.carrier)
    inter_subset_left (fun p ↦ by rw [hL]; exact hBP p)
  let eQ := subsurfaceBoundaryHomeomorph Q (K := P.carrier ∩ Q.carrier)
    inter_subset_right (fun q ↦ by rw [hL]; exact hBQi q)
  exact ⟨P, Q, hP, hQ, hcover, hL, eP, eQ, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- When both typed boundaries are the actual common seam, each boundary
component count is the seam's topological component count. -/
public theorem card_boundary_components_eq_of_common_seam
    (P Q : CompactSmoothSubsurface M n)
    (eP : P.boundary ≃ₜ ↥(P.carrier ∩ Q.carrier))
    (eQ : Q.boundary ≃ₜ ↥(P.carrier ∩ Q.carrier)) :
    Nat.card (ConnectedComponents P.boundary) =
      Nat.card (ConnectedComponents ↥(P.carrier ∩ Q.carrier)) ∧
    Nat.card (ConnectedComponents Q.boundary) =
      Nat.card (ConnectedComponents ↥(P.carrier ∩ Q.carrier)) :=
  ⟨Nat.card_congr (connectedComponentsHomeomorph eP).toEquiv,
    Nat.card_congr (connectedComponentsHomeomorph eQ).toEquiv⟩

section Seam

variable {X : Type*} [TopologicalSpace X]

/-- The cochain difference associated to the actual seam of a closed cover.
The target has a coordinate for every seam component, including parallel
seam components joining the same two carrier components. -/
@[expose] public noncomputable def closedCoverSeamDifference (U V : Set X) :
    ((ConnectedComponents U ⊕ ConnectedComponents V) → ZMod 2) →ₗ[ZMod 2]
      (ConnectedComponents ↥(U ∩ V) → ZMod 2) :=
  endpointDifference
    (Sum.inl ∘ Continuous.connectedComponentsMap (continuous_inclusion (inter_subset_left : U ∩ V ⊆ U)))
    (Sum.inr ∘ Continuous.connectedComponentsMap (continuous_inclusion (inter_subset_right : U ∩ V ⊆ V)))

/-- The dimension of the mod-two graph cohomology of a closed material cover
records the exact cycle contribution of all the seam components. It is the
dimension of the quotient of seam cochains by the endpoint differences. -/
public theorem finrank_quotient_closedCoverSeamDifference_add_side_components
    {U V : Set X} [Finite (ConnectedComponents U)] [Finite (ConnectedComponents V)]
    [Finite (ConnectedComponents ↥(U ∩ V))]
    (hU : IsClosed U) (hV : IsClosed V) (hcover : U ∪ V = univ) :
    Module.finrank (ZMod 2) ((ConnectedComponents ↥(U ∩ V) → ZMod 2) ⧸
      LinearMap.range (closedCoverSeamDifference U V)) +
      Nat.card (ConnectedComponents U) + Nat.card (ConnectedComponents V) =
        Nat.card (ConnectedComponents ↥(U ∩ V)) + Nat.card (ConnectedComponents X) := by
  classical
  let := Fintype.ofFinite (ConnectedComponents U ⊕ ConnectedComponents V)
  let := Fintype.ofFinite (ConnectedComponents ↥(U ∩ V))
  let l := Continuous.connectedComponentsMap (continuous_inclusion (inter_subset_left : U ∩ V ⊆ U))
  let r := Continuous.connectedComponentsMap (continuous_inclusion (inter_subset_right : U ∩ V ⊆ V))
  have hG : endpointGraph (Sum.inl ∘ l) (Sum.inr ∘ r) = boundaryIncidenceGraph l r := by
    ext v w
    simp only [endpointGraph, boundaryIncidenceGraph, SimpleGraph.fromRel_adj, Function.comp_apply]
    simp only [eq_comm]
  have hRank := finrank_range_endpointDifference_add_card_components (K := ZMod 2)
    (Sum.inl ∘ l) (Sum.inr ∘ r)
  change Module.finrank (ZMod 2) (LinearMap.range (closedCoverSeamDifference U V)) +
    Nat.card (endpointGraph (Sum.inl ∘ l) (Sum.inr ∘ r)).ConnectedComponent = _ at hRank
  rw [hG, Nat.card_congr (connectedComponentsEquivOfClosedUnion hU hV hcover),
    ← Nat.card_eq_fintype_card, Nat.card_sum] at hRank
  have hQuot := (LinearMap.range (closedCoverSeamDifference U V)).finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hQuot
  omega

end Seam

end LeanGeometry.Ilmanen1995
