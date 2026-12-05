module

public import LeanGeometry.Ilmanen1995.FiniteRadialSlitPatches
import all LeanGeometry.Ilmanen1995.FiniteRadialSlitPatches
public import LeanGeometry.Ilmanen1995.StraightSlitLocalRays
import Mathlib.Data.Finset.Sort

/-! # Order the actual outgoing slit directions around the material center -/

namespace LeanGeometry.Ilmanen1995

open Function Set

local notation "S¹" => AddCircle (1 : ℝ)

/-- The chosen starting ray has angular phase zero. -/
public theorem slitRayDirection_zero (base : Circle) : slitRayDirection base 0 = base := by
  change base * AddCircle.homeomorphCircle _ (0 : S¹) = base
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero,mul_one]

/-- A finite family of distinct unit outgoing rays determines a strict
angular subdivision, starting at the specified ray. The prefix of the
nodes indexes the given rays themselves and the final node closes the
period. This applies to any finite actual endpoint fiber with injective
unit directions. -/
public theorem exists_slitRayPhaseOrder {D : Type*} [Fintype D] {m : ℕ}
    (hm : 0 < m) (hCard : Fintype.card D = m) (ray : D → Circle) (hRay : Injective ray) (d₀ : D) :
    ∃ (order : Fin m ≃ D) (nodes : Fin (m+1) → ℝ),
      StrictMono nodes ∧ nodes 0 = 0 ∧ nodes (Fin.last m) = 1 ∧ order ⟨0,hm⟩ = d₀ ∧
      ∀ i : Fin m, slitRayDirection (ray d₀) (nodes i.castSucc : S¹) = ray (order i) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  let phase (d : D) : ℝ := ((AddCircle.equivIco (1 : ℝ) 0) ((slitRayDirection (ray d₀)).symm (ray d))).val
  have hPhase (d : D) : phase d ∈ Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using ((AddCircle.equivIco (1 : ℝ) 0) ((slitRayDirection (ray d₀)).symm (ray d))).property
  have hInj : Injective phase := fun a b h ↦ hRay ((slitRayDirection (ray d₀)).symm.injective
    ((AddCircle.equivIco (1 : ℝ) 0).injective (Subtype.ext h)))
  have hPhase0 : phase d₀ = 0 := by
    have ha : (slitRayDirection (ray d₀)).symm (ray d₀) = 0 :=
      (slitRayDirection (ray d₀)).symm_apply_eq.mpr (slitRayDirection_zero _).symm
    have hMem : (0 : ℝ) ∈ Ico (0 : ℝ) (0+1) := by norm_num
    have h := AddCircle.equivIco_coe_eq hMem
    rw [AddCircle.coe_zero] at h
    exact congrArg Subtype.val (ha ▸ h)
  let _ : LinearOrder D := LinearOrder.lift' phase hInj
  let e : Fin m ≃o D := Fintype.orderIsoFinOfCardEq D hCard
  let nodes : Fin (m+1) → ℝ := Fin.lastCases 1 (phase ∘ e)
  have hn (i : Fin m) : nodes i.castSucc = phase (e i) := Fin.lastCases_castSucc i
  have hend : nodes (Fin.last m) = 1 := Fin.lastCases_last
  have hE0 : e 0 = d₀ := by
    have h : e 0 ≤ e (e.symm d₀) := e.monotone (Fin.zero_le _)
    have h' : phase (e 0) ≤ phase d₀ := by
      change phase (e 0) ≤ phase (e (e.symm d₀)) at h
      simpa only [e.apply_symm_apply d₀] using h
    exact hInj (le_antisymm h' (hPhase0 ▸ (hPhase (e 0)).1))
  refine ⟨e.toEquiv,nodes,?_,?_,hend,hE0,?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [hn,hend]; exact (hPhase (e i)).2
      | cast j =>
        rw [hn,hn]
        exact e.strictMono hij
  · rw [← Fin.castSucc_zero (n := m),hn,hE0,hPhase0]
  · intro i
    rw [hn]
    have h : (phase (e i) : S¹) = (slitRayDirection (ray d₀)).symm (ray (e i)) := AddCircle.coe_equivIco
    exact (congrArg (slitRayDirection (ray d₀)) h).trans ((slitRayDirection (ray d₀)).apply_symm_apply _)

/-- At an actual common endpoint of a finite planar straight slit family,
the sorted nodal rays recover exactly the graph on a sufficiently small
closed material screen. The graph has no other point in that screen.
Each positive radial point lies in the open edge of its own endpoint. -/
public theorem exists_ordered_straightSlit_endpoint_rays {ι : Type*} [Finite ι]
    (u v : ι → ℂ) (hne : ∀ i, u i ≠ v i)
    (hMarked : ∀ i, (0 : ℂ) ∉ openSegment ℝ (u i) (v i))
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (u i) (v i)) (segment ℝ (u j) (v j)))
    {W : Set ℂ} (hW : W ∈ nhds (0 : ℂ))
    (d₀ : {d : ι × Bool // straightSegmentEndpoint u v d = 0}) :
    let D := {d : ι × Bool // straightSegmentEndpoint u v d = 0}
    let ray (d : D) := straightSegmentOutgoingUnitRay u v 0 d.val
    ∃ (m : ℕ) (hm : 0 < m) (order : Fin m ≃ D) (nodes : Fin (m+1) → ℝ) (base : Circle) (r : ℝ),
      0 < r ∧ Metric.closedBall (0 : ℂ) r ⊆ W ∧ StrictMono nodes ∧ nodes 0 = 0 ∧
      nodes (Fin.last m) = 1 ∧ order ⟨0,hm⟩ = d₀ ∧
      (base : ℂ) = ray d₀ ∧
      (∀ i : Fin m, ((slitRayDirection base (nodes i.castSucc : S¹) : Circle) : ℂ) = ray (order i)) ∧
      ((⋃ i, segment ℝ (u i) (v i)) ∩ Metric.closedBall (0 : ℂ) r =
        slitRadialRays base r (range fun i : Fin m ↦ (nodes i.castSucc : S¹))) ∧
      ∀ i : Fin m, ∀ s ∈ Ioc 0 r, s • ray (order i) ∈
        openSegment ℝ (u (order i).val.1) (v (order i).val.1) := by
  intro D ray
  obtain ⟨ρ,hρ,hWρ,hUnit,hInj,hRaw,hEdges⟩ := exists_straightEdge_local_radial_decomposition
    hne hMarked hDisjoint hW
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Nonempty D := ⟨d₀⟩
  let m := Fintype.card D
  have hm : 0 < m := Fintype.card_pos
  have hNorm (d : D) : ‖ray d‖ = 1 := hUnit d
  let unitRay (d : D) : Circle := ⟨ray d,mem_sphere_zero_iff_norm.mpr (hNorm d)⟩
  have hUnitInj : Injective unitRay := fun _ _ h ↦ hInj (congrArg Subtype.val h)
  obtain ⟨order,nodes,hMon,hStart,hEnd,hFirst,hAngles⟩ :=
    exists_slitRayPhaseOrder hm rfl unitRay hUnitInj d₀
  let r := ρ/2
  have hr : 0 < r := half_pos hρ
  have hrρ : r < ρ := half_lt_self hρ
  let base := unitRay d₀
  have hRead (i : Fin m) : ((slitRayDirection base (nodes i.castSucc : S¹) : Circle) : ℂ) = ray (order i) :=
    congrArg Subtype.val (hAngles i)
  refine ⟨m,hm,order,nodes,base,r,hr,(Metric.closedBall_subset_ball hrρ).trans hWρ,
    hMon,hStart,hEnd,hFirst,rfl,hRead,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨hGraph,hBall⟩
      have hx := hRaw ▸ (show x ∈ (⋃ i, segment ℝ (u i) (v i)) ∩ Metric.ball (0 : ℂ) ρ from
        ⟨hGraph,Metric.closedBall_subset_ball hrρ hBall⟩)
      obtain ⟨d,hd⟩ := mem_iUnion.mp hx
      obtain ⟨s,hs,he⟩ := hd
      have he' : s • ray d = x := by simpa only [zero_add] using he
      have hsR : s ≤ r := by
        have hN : ‖s • ray d‖ ≤ r := by
          rw [he']; simpa only [Metric.mem_closedBall,dist_zero_right] using hBall
        simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,hNorm d,mul_one] using hN
      let i := order.symm d
      refine ⟨(s,(nodes i.castSucc : S¹)),⟨⟨hs.1,hsR⟩,i,rfl⟩,?_⟩
      change s • ((slitRayDirection base (nodes i.castSucc : S¹) : Circle) : ℂ) = x
      rw [hRead,order.apply_symm_apply]
      exact he'
    · rintro ⟨⟨s,θ⟩,⟨hs,i,hi⟩,he⟩
      change (nodes i.castSucc : S¹) = θ at hi
      subst θ
      have he' : s • ray (order i) = x := by simpa only [hRead] using he
      have hx : x ∈ ⋃ d : D, (fun t : ℝ ↦ 0+t • ray d) '' Ico 0 ρ :=
        mem_iUnion.mpr ⟨order i,s,⟨hs.1,hs.2.trans_lt hrρ⟩,by simpa only [zero_add] using he'⟩
      refine ⟨(hRaw.symm ▸ hx).1,?_⟩
      rw [← he',Metric.mem_closedBall,dist_zero_right,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg hs.1,hNorm (order i),mul_one]
      exact hs.2
  · intro i s hs
    simpa only [zero_add] using hEdges (order i) s ⟨hs.1,hs.2.trans_lt hrρ⟩

end LeanGeometry.Ilmanen1995
