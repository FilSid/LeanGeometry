module

public import LeanGeometry.Ilmanen1995.MaterialSlitLocalRays
public import LeanGeometry.Ilmanen1995.FiniteSlitRayAngleOrder

/-! # Compact patches on the actual subdivided material slit graph -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Function Metric Set Topology
open scoped Topology

local notation "S¹" => AddCircle (1 : ℝ)

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] {U V : Set M}
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)

local notation "Γ" => Sum.elim α F.path
local notation "E" => Σ i, Fin (n i)
local notation "K" => Σ j : Fin (F.cuts f).length, Fin (n (Sum.inr (Sigma.mk f j)))
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "D(" x ")" => {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}
local notation "I" => Icc (0 : ℝ) 1

include data in
set_option maxHeartbeats 1000000 in
/-- At a marked actual slit endpoint, the whole refined slit graph near the
point is the nodal-ray locus of closed embedded banks in a material chart.
The explicit ray identification glues precisely to the material image of
the closed screen, and the tagged banks have a distinct center for each
sector. -/
public theorem exists_commonSlitGraph_compact_radial_patches [Finite ι]
    [Finite (ConnectedComponents ↥U)]
    (hαOutside : ∀ i, Disjoint (α i '' I) U) (x : M)
    (hx : x ∈ connectedComponentIn U (F.representative f).val) (hxV : x ∈ V)
    (d₀ : D(x)) :
    ∃ (e : OpenPartialHomeomorph ℂ M) (m : ℕ) (hm : 0 < m) (order : Fin m ≃ D(x))
      (nodes : Fin (m+1) → ℝ) (base : Circle) (r : ℝ) (hr : 0 < r)
      (hMon : StrictMono nodes) (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1),
      let S := closedBall (0 : ℂ) r
      let cut : Set ℂ := slitRadialRays base r (range fun i : Fin m ↦ (nodes i.castSucc : S¹))
      (∀ z, e z = (F.chart f).symm ((F.chart f) x+z)) ∧ e 0 = x ∧ S ⊆ e.source ∧ order ⟨0,hm⟩ = d₀ ∧
      ((⋃ d : E, periodicGraphClosedEdge Γ p d) ∩ (e '' S) = e '' cut) ∧
      (∀ i : Fin m, ∀ s ∈ Ioc 0 r,
        e (s • ((slitRayDirection base (nodes i.castSucc : S¹) : Circle) : ℂ)) ∈
          periodicGraphOpenEdge Γ p (lift (order i).val.1)) ∧
      (∀ i : Fin m, IsClosedEmbedding
        (fun z : ↥(S ∩ slitClosedRadialSector base r (nodes i.castSucc) (nodes i.succ)) ↦ e z.val)) ∧
      (∃ H : Quotient (finiteRadialSlitGlueSetoid base hr.le nodes hMon.monotone hStart hEnd S) ≃ₜ ↥(e '' S),
        ∀ w : FiniteRadialSlitBanks base r nodes S, (H (Quotient.mk _ w)).val = e w.2.val) ∧
      Nonempty (Fin m ≃ {w : FiniteRadialSlitBanks base r nodes S // e w.2.val = x}) := by
  classical
  obtain ⟨ρ,hρ,hTarget,_,hUnit,hInj,hGraph,hOpen⟩ :=
    exists_commonSlitGraph_local_radial_decomposition F α data f hαOutside x hx hxV
  let c := F.chart f
  let ray (a : D(x)) : ℂ := straightSegmentOutgoingUnitRay
    (fun d : K ↦ c (periodicEdgeEndpoint Γ p (lift d,false)))
    (fun d : K ↦ c (periodicEdgeEndpoint Γ p (lift d,true))) (c x) a.val
  have hNorm (d : D(x)) : ‖ray d‖ = 1 := hUnit d
  let _ : Fintype (D(x)) := Fintype.ofFinite _
  let _ : Nonempty (D(x)) := ⟨d₀⟩
  let m := Fintype.card (D(x))
  have hm : 0 < m := Fintype.card_pos
  let unitRay (d : D(x)) : Circle := ⟨ray d,mem_sphere_zero_iff_norm.mpr (hNorm d)⟩
  have hUnitInj : Injective unitRay := fun _ _ h ↦ hInj (congrArg Subtype.val h)
  obtain ⟨order,nodes,hMon,hStart,hEnd,hFirst,hAngles⟩ :=
    exists_slitRayPhaseOrder hm rfl unitRay hUnitInj d₀
  let base := unitRay d₀
  have hRead (i : Fin m) : ((slitRayDirection base (nodes i.castSucc : S¹) : Circle) : ℂ) = ray (order i) :=
    congrArg Subtype.val (hAngles i)
  let e : OpenPartialHomeomorph ℂ M := (Homeomorph.addLeft (c x)).transOpenPartialHomeomorph c.symm
  have hEval (z : ℂ) : e z = c.symm (c x+z) := rfl
  have hS (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : z ∈ e.source := by
    apply hTarget
    change c x+z ∈ ball (c x) ρ
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hrρ : r < ρ := half_lt_self hρ
  let S := closedBall (0 : ℂ) r
  have hSource : S ⊆ e.source := fun z hz ↦ hS z (closedBall_subset_ball hrρ hz)
  have hxS : x ∈ c.source := F.closure_source f (subset_closure hx)
  have hZero : e 0 = x := by rw [hEval,add_zero,c.left_inv hxS]
  have hIn (z : ℂ) (hz : z ∈ S) :
      e z ∈ c.symm '' ball (c x) ρ := by
    refine ⟨c x+z,?_,(hEval z).symm⟩
    have hz' := closedBall_subset_ball hrρ hz
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz'
  have hRayBall (d : D(x)) {s : ℝ} (hs : s ∈ Ico 0 ρ) : s • ray d ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,hNorm d,mul_one]
    exact hs.2
  have hRayClosed (d : D(x)) {s : ℝ} (hs : s ∈ Icc 0 r) : s • ray d ∈ S := by
    change s • ray d ∈ closedBall (0 : ℂ) r
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,hNorm d,mul_one]
    exact hs.2
  refine ⟨e,m,hm,order,nodes,base,r,hr,hMon,hStart,hEnd,hEval,hZero,hSource,hFirst,?_,?_,
    finiteRadialSlitBank_isClosedEmbedding e base r nodes (isCompact_closedBall 0 r) hSource,
    exists_finiteRadialSlitGlue_homeomorph e base hr.le nodes hMon hStart hEnd
      (isCompact_closedBall 0 r) Subset.rfl hSource,?_⟩
  · ext y
    constructor
    · rintro ⟨hy,z,hz,rfl⟩
      have hh := hGraph ▸ (show e z ∈ (⋃ d : E, periodicGraphClosedEdge Γ p d) ∩
        (c.symm '' ball (c x) ρ) from ⟨hy,hIn z hz⟩)
      obtain ⟨d,hd⟩ := mem_iUnion.mp hh
      obtain ⟨s,hs,he⟩ := hd
      have hcoord : s • ray d = z := e.injOn (hS _ (hRayBall d hs)) (hSource hz)
        ((hEval _).trans he)
      have hsR : s ≤ r := by
        have hN : ‖s • ray d‖ ≤ r := by rw [hcoord]; simpa only [S,mem_closedBall,dist_zero_right] using hz
        simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,hNorm d,mul_one] using hN
      let i := order.symm d
      refine ⟨z,⟨(s,(nodes i.castSucc : S¹)),⟨⟨hs.1,hsR⟩,i,rfl⟩,?_⟩,rfl⟩
      change s • ((slitRayDirection base (nodes i.castSucc : S¹) : Circle) : ℂ) = z
      rwa [hRead,order.apply_symm_apply]
    · rintro ⟨z,⟨⟨s,θ⟩,⟨hs,i,hi⟩,he⟩,rfl⟩
      change (nodes i.castSucc : S¹) = θ at hi
      subst θ
      have he' : s • ray (order i) = z := by simpa only [hRead] using he
      have hLoc : e z ∈ ⋃ a : D(x), (fun t : ℝ ↦ c.symm (c x+t • ray a)) '' Ico 0 ρ := by
        refine mem_iUnion.mpr ⟨order i,s,⟨hs.1,hs.2.trans_lt hrρ⟩,?_⟩
        exact (hEval _).symm.trans (congrArg e he')
      exact ⟨(hGraph.symm ▸ hLoc).1,z,he' ▸ hRayClosed (order i) hs,rfl⟩
  · intro i s hs
    rw [hRead,hEval]
    exact hOpen (order i) s ⟨hs.1,hs.2.trans_lt hrρ⟩
  · have h0 : (0 : ℂ) ∈ S := mem_closedBall_self hr.le
    have H := finiteRadialSlitCenterFiber e base hr.le nodes hMon.monotone h0 hSource
    rw [hZero] at H
    exact ⟨H⟩

end

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
