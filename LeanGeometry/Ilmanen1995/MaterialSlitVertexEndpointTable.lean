module

public import LeanGeometry.Ilmanen1995.MaterialSlitVertexEndpointTableLimits
public import LeanGeometry.Ilmanen1995.MaterialSlitVertexGermIncidenceThrough
import all LeanGeometry.Ilmanen1995.MaterialSlitLocalRays

/-! # The two signed material ports of each actual internal vertex bank -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "S¹" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

/-- The two ports of an ordered radial bank. The outgoing port uses the
initial ray's chosen sign, while the incoming port uses the opposite
sign along the next ray. -/
@[expose] public def slitRadialBankPortEquiv {m : ℕ} (after : Fin m → Bool) :
    Fin m × Bool ≃ Fin m × Bool where
  toFun z := if z.2 then (finRotate m z.1, !(after (finRotate m z.1))) else (z.1,after z.1)
  invFun z := if z.2 = after z.1 then (z.1,false) else ((finRotate m).symm z.1,true)
  left_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [-finRotate_apply,-finRotate_symm_apply]
  right_inv := by
    rintro ⟨i,b⟩
    cases h : after i <;> cases b <;> simp [h,-finRotate_apply,-finRotate_symm_apply]

@[simp] public theorem slitRadialBankPortEquiv_outgoing {m : ℕ} (after : Fin m → Bool) (i : Fin m) :
    slitRadialBankPortEquiv after (i,false) = (i,after i) := rfl

@[simp] public theorem slitRadialBankPortEquiv_incoming {m : ℕ} (after : Fin m → Bool) (i : Fin m) :
    slitRadialBankPortEquiv after (i,true) = (finRotate m i,!(after (finRotate m i))) := rfl

private theorem finRotate_ne_of_one_lt {m : ℕ} (hm : 1 < m) (i : Fin m) : finRotate m i ≠ i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  by_cases h : i = Fin.last k
  · subst i
    rw [finRotate_last]
    intro hEq
    have h' := congrArg Fin.val hEq
    change 0 = k at h'
    omega
  · intro hEq
    exact ((lt_finRotate_iff_ne_last i).mpr h).ne (hEq.symm)

private theorem normalizedOutgoingFilter_neBot :
    NeBot (comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))) := by
  apply comap_neBot_iff.mpr
  intro T hT
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨t,ht,hI⟩ := mem_closure_iff_nhds.mp h0 T hT
  exact ⟨⟨t,hI⟩,ht⟩

/-- The intrinsic lift of a named radial bank at its physical center. -/
@[expose] public noncomputable def MaterialSlitRadialBankBasis.centerBankLift
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}
    (B : MaterialSlitRadialBankBasis A x m) (j : Fin m) : MaterialCutOpen A :=
  let g := MaterialBankGerm.ofBank B.centeredFamily j
  ⟨⟨x,g.mem_closure_of_isOn g.isOn_face⟩,g⟩

/-- The center bank labels enumerate exactly the material cut-open fiber. -/
public theorem MaterialSlitRadialBankBasis.centerBankLift_bijective
    {M : Type*} [TopologicalSpace M] [T2Space M] {A : Set M} {x : M} {m : ℕ}
    (B : MaterialSlitRadialBankBasis A x m) :
    Bijective (fun j ↦ (⟨B.centerBankLift j,rfl⟩ : {q : MaterialCutOpen A // q.project.val = x})) := by
  refine ⟨?_,?_⟩
  · intro i j h
    have hLift := congrArg Subtype.val h
    have hEq : MaterialBankGerm.ofBank B.centeredFamily i = MaterialBankGerm.ofBank B.centeredFamily j := by
      have hSide {a b : MaterialCutOpen A} (he : a = b) : HEq a.side b.side := by
        cases he
        rfl
      exact eq_of_heq (hSide hLift)
    exact (MaterialBankGerm.equivBank B.centeredFamily).injective hEq
  · rintro ⟨⟨⟨z,hz⟩,g⟩,he⟩
    change z = x at he
    subst z
    obtain ⟨j,hj⟩ := (MaterialBankGerm.equivBank B.centeredFamily).surjective g
    exact ⟨j,Subtype.ext (by cases hj; rfl)⟩

namespace MaterialFaceSlitFamily

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]
  {U V : Set M} [Finite (ConnectedComponents ↥U)]
  (F : MaterialFaceSlitFamily U) (α : ι → ℝ → M)
  {n : ι ⊕ F.Cut → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) V n p)
  (f : ConnectedComponents ↥U)
  (hU : IsOpen U) (hOutside : ∀ a, Disjoint (α a '' I) U)

local notation "Γ" => Sum.elim α F.path
local notation "E" => (Σ i, Fin (n i))
local notation "K" => (RefinedSlitIndex F (n := n) f)
local notation "lift" => fun d : K ↦ (Sigma.mk (Sum.inr (Sigma.mk f (Sigma.fst d))) (Sigma.snd d) : E)
local notation "End(" x ")" =>
  {a : K × Bool // periodicEdgeEndpoint Γ p (lift (Prod.fst a),Prod.snd a) = x}
local notation "A" => F.finalFace f
local notation "L" => comap (Subtype.val : I° → ℝ) (𝓝 (0 : ℝ))

/-- The true signed open-edge lift at a local endpoint port. The
independent Boolean coordinates give the outgoing parameter's endpoint
and the fixed material side, respectively. -/
@[expose] public noncomputable def refinedSlitVertexPortLift {x : M}
    (q : End(x) × Bool) (t : I°) : MaterialCutOpen A :=
  F.refinedSlitOpenEdgeLift α data hU hOutside f q.1.val.1 q.2
    (F.refinedSlitDirectedOpenPoint α data f q.1.val.1 q.1.val.2 t)

section Table

variable {x : M} {m : ℕ}

local notation "Ray(" B "," i "," t ")" => MaterialSlitRadialBankBasis.chart B
    (t • ((slitRayDirection (MaterialSlitRadialBankBasis.base B)
      (MaterialSlitRadialBankBasis.nodes B (Fin.castSucc i) : S¹) : Circle) : ℂ))

/-- Given the actual radial fan and its refined local endpoint order,
every bank receives exactly its two neighboring actual signed ports.
The readout is the one-sided limit in the normalized edge parameter. -/
public theorem exists_radialSlit_endpointTable
    (B : MaterialSlitRadialBankBasis A x m) (order : Fin m ≃ End(x)) (hm : 1 < m)
    (hRay : ∀ i t, t ∈ Ioo 0 B.radius → Ray(B,i,t) ∈ F.refinedSlitOpenEdge α p f (order i).val.1) :
    ∃ (after : Fin m → Bool) (ports : Fin m × Bool ≃ (End(x) × Bool)),
      (∀ i, ports (i,false) = (order i,after i) ∧
        ports (i,true) = (order (finRotate m i),!(after (finRotate m i)))) ∧
      ∀ i b, Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside (ports (i,b))) L
        (𝓝 (B.centerBankLift i)) := by
  classical
  let Occupies (i j : Fin m) (b : Bool) := ∀ t (ht : t ∈ Ioo 0 B.radius),
    (F.refinedSlitOpenEdgeLift α data hU hOutside f (order i).val.1 b
      ⟨Ray(B,i,t),hRay i t ht⟩).side.IsOn (B.bank B.radius j)
  have hExists (i j : Fin m) (hj : i = j ∨ i = finRotate m j) : ∃ b, Occupies i j b := by
    obtain ⟨b,hOn,_⟩ := F.exists_fixedSignedLift_on_radial_bank α data hU hOutside f
      (order i).val.1 B i j (hRay i) hj
    exact ⟨b,fun t ht ↦ hOn ⟨t,ht⟩⟩
  choose after hAfter using fun i ↦ hExists i i (Or.inl rfl)
  have hBefore (i : Fin m) : Occupies (finRotate m i) i (!(after (finRotate m i))) := by
    obtain ⟨c,hc⟩ := hExists (finRotate m i) i (Or.inr rfl)
    have hNe : c ≠ after (finRotate m i) := by
      intro he
      let t := B.radius/2
      have ht : t ∈ Ioo 0 B.radius := ⟨half_pos B.radius_pos,half_lt_self B.radius_pos⟩
      have h₁ := hc t ht
      have h₂ := hAfter (finRotate m i) t ht
      have hDis := (B.localBanks B.radius_pos le_rfl).disjoint_bank
        (finRotate_ne_of_one_lt hm i).symm
      rw [he] at h₁
      exact (F.refinedSlitOpenEdgeLift α data hU hOutside f (order (finRotate m i)).val.1
        (after (finRotate m i)) ⟨Ray(B,(finRotate m i),t),hRay (finRotate m i) t ht⟩).side.not_isOn_empty
        (MaterialBankGerm.isOn_mono (MaterialBankGerm.isOn_inter_iff.mpr ⟨h₁,h₂⟩)
          (disjoint_iff_inter_eq_empty.mp hDis).subset)
    exact Bool.eq_not_of_ne hNe ▸ hc
  let e := (slitRadialBankPortEquiv after).trans (Equiv.prodCongr order (Equiv.refl Bool))
  have he₀ (i : Fin m) : e (i,false) = (order i,after i) := rfl
  have he₁ (i : Fin m) : e (i,true) = (order (finRotate m i),!(after (finRotate m i))) := rfl
  refine ⟨after,e,fun i ↦ ⟨he₀ i,he₁ i⟩,?_⟩
  have hLimit (i j : Fin m) (b : Bool) (h : Occupies i j b) :
      Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside (order i,b)) L
        (𝓝 (B.centerBankLift j)) :=
    F.tendsto_refinedSlitOpenEdgeLift_of_radial_bank α data f (order i).val.1 B i hU hOutside
      (order i).val.2 b j (order i).property (hRay i) h
  intro i b
  cases b
  · rw [he₀]
    exact hLimit i i _ (hAfter i)
  · rw [he₁]
    exact hLimit (finRotate m i) i _ (hBefore i)

/-- The actual ordered rays at an internal marked slit vertex give an
exhaustive table of the two endpoint ports of each material bank.
Every limit fiber over the physical center has exactly two labels.
The paired shores use the same normalized interval and the same
common subdivision as the original construction. -/
public theorem exists_internalSlit_vertexEndpointTable
    (x : M) (hx : x ∈ connectedComponentIn U (F.representative f).val)
    (hMark : x ∈ V) (hVertex : x ∈ periodicGraphVertices Γ p)
    (hSlit : x ∈ ⋃ d : F.Cut, F.path d '' I) :
    ∃ (m : ℕ) (B : MaterialSlitRadialBankBasis A x m)
      (order : Fin m ≃ End(x)) (after : Fin m → Bool)
      (ports : Fin m × Bool ≃ (End(x) × Bool)),
      (∀ i, ports (i,false) = (order i,after i) ∧
        ports (i,true) = (order (finRotate m i),!(after (finRotate m i)))) ∧
      (∀ i b, Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside (ports (i,b))) L
        (𝓝 (B.centerBankLift i))) ∧
      (∀ q : MaterialCutOpen A, q.project.val = x → ∃! i : Fin m, B.centerBankLift i = q) ∧
      ∀ (i : Fin m) (e : End(x) × Bool),
        Tendsto (F.refinedSlitVertexPortLift α data f hU hOutside e) L
          (𝓝 (B.centerBankLift i)) ↔ e = ports (i,false) ∨ e = ports (i,true) := by
  obtain ⟨_,_,_,hOther,_,_,_,_⟩ :=
    F.exists_commonSlitGraph_local_radial_decomposition α data f hOutside x hx hMark
  let J (a : End(x)) : {d : E × Bool // periodicEdgeEndpoint Γ p d = x} :=
    ⟨(lift a.val.1,a.val.2),a.property⟩
  have hJ : Bijective J := by
    refine ⟨?_,?_⟩
    · intro a b h
      have hv : (lift a.val.1,a.val.2) = (lift b.val.1,b.val.2) := congrArg Subtype.val h
      have hFirst : a.val.1 = b.val.1 := lift_injective F f (congrArg Prod.fst hv)
      have hSecond : a.val.2 = b.val.2 := congrArg (fun d : E × Bool ↦ d.2) hv
      exact Subtype.ext (Prod.ext hFirst hSecond)
    · rintro ⟨⟨d,b⟩,hd⟩
      have hp : p d.1 d.2.castSucc ≤ p d.1 d.2.succ :=
        (data.ordered d.1).2.1.monotone (Fin.castSucc_le_succ d.2)
      have hC : x ∈ periodicGraphClosedEdge Γ p d := by
        rw [← hd]
        cases b
        · exact mem_image_of_mem _ (left_mem_Icc.mpr hp)
        · exact mem_image_of_mem _ (right_mem_Icc.mpr hp)
      obtain ⟨k,rfl⟩ := hOther d hC
      exact ⟨⟨(k,b),hd⟩,rfl⟩
  let Jₑ := Equiv.ofBijective J hJ
  obtain ⟨m,B,native,hEval,hInc⟩ :=
    F.exists_internalSlit_vertexGermIncidence α data f hU hOutside x hx hMark hVertex
  let order := native.trans Jₑ.symm
  have hRead (i : Fin m) : J (order i) = native i := Jₑ.apply_symm_apply (native i)
  have hEdge (i : Fin m) : lift (order i).val.1 = (native i).val.1 :=
    congrArg (fun z : {d : E × Bool // periodicEdgeEndpoint Γ p d = x} ↦ z.val.1) (hRead i)
  have hRay (i : Fin m) (t : ℝ) (ht : t ∈ Ioo 0 B.radius) :
      Ray(B,i,t) ∈ F.refinedSlitOpenEdge α p f (order i).val.1 := by
    change Ray(B,i,t) ∈ periodicGraphOpenEdge Γ p (lift (order i).val.1)
    rw [hEdge i]
    exact (hInc B.radius_pos le_rfl (Ioo_subset_Ioc_self ht) i).1
  obtain ⟨_,i,j,_,hNe,_,_,_⟩ := F.exists_internalSlit_antipodal_endpoint_pair α data f hU hx hSlit
    B native hEval (fun i t ht ↦ (hInc B.radius_pos le_rfl ht i).1)
  have hm : 1 < m := by
    by_contra! h
    exact hNe (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  obtain ⟨after,ports,hPorts,hLimit⟩ := F.exists_radialSlit_endpointTable α data f hU hOutside B order hm hRay
  refine ⟨m,B,order,after,ports,hPorts,hLimit,?_,?_⟩
  · intro q hx
    obtain ⟨i,hi⟩ := B.centerBankLift_bijective.2 ⟨q,hx⟩
    refine ⟨i,congrArg Subtype.val hi,?_⟩
    intro j hj
    exact B.centerBankLift_bijective.1 (Subtype.ext (hj.trans (congrArg Subtype.val hi).symm))
  · intro i e
    refine ⟨?_,?_⟩
    · intro h
      let _ : NeBot L := normalizedOutgoingFilter_neBot
      let _ : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
      obtain ⟨⟨j,b⟩,rfl⟩ := ports.surjective e
      have he := tendsto_nhds_unique (hLimit j b) h
      have hEq : j = i := B.centerBankLift_bijective.1 (Subtype.ext he)
      subst j
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hLimit i false
      · exact hLimit i true

end Table

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
