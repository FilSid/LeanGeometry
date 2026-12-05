module

public import LeanGeometry.Ilmanen1995.MaterialRadialBankRestriction
public import LeanGeometry.Ilmanen1995.MaterialSlitVertexEndpointTable
public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinement
import all LeanGeometry.Ilmanen1995.MaterialSlitVertexGermIncidence

/-! # Neighboring fine banks at the rays retained by a slit prefix -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Metric Set Topology

local notation "Phase" => AddCircle (1 : ℝ)

/-- The retained angular nodes give a canonical increasing enumeration of
the original retained ray indices, including the original origin ray. -/
public theorem exists_retained_slit_phase_order {m : ℕ}
    {nodes : Fin (m+1) → ℝ} (hMon : StrictMono nodes)
    (hStart : nodes 0 = 0) (hEnd : nodes (Fin.last m) = 1)
    (s : Finset (Fin m)) (hzero : ∃ i ∈ s, i.val = 0) :
    ∃ (q : ℕ) (v : Fin (q+1) → ℝ) (β : Fin q ≃ ↥s),
      0 < q ∧ StrictMono v ∧ v 0 = 0 ∧ v (Fin.last q) = 1 ∧
      slitNodalRayPhases v = {θ : Phase | ∃ i ∈ s, (nodes i.castSucc : Phase) = θ} ∧
      StrictMono (fun j ↦ (β j).val) ∧ ∀ j, v j.castSucc = nodes (β j).val.castSucc := by
  classical
  obtain ⟨q,v,hq,hV,hV0,hV1,hPh⟩ :=
    exists_ordered_retained_slit_ray_phases hMon hStart hEnd s hzero
  have hExists (j : Fin q) : ∃ i : ↥s, (nodes i.val.castSucc : Phase) = (v j.castSucc : Phase) := by
    have hj : (v j.castSucc : Phase) ∈ slitNodalRayPhases v := ⟨j,rfl⟩
    obtain ⟨i,hi,he⟩ := hPh ▸ hj
    exact ⟨⟨i,hi⟩,he⟩
  choose b hb using hExists
  have hB : Bijective b := by
    constructor
    · intro i j h
      exact nodalPhase_injective v hV hV0 hV1 ((hb i).symm.trans ((congrArg
        (fun (i : ↥s) ↦ (nodes i.val.castSucc : Phase)) h).trans (hb j)))
    · intro z
      have hz : (nodes z.val.castSucc : Phase) ∈ slitNodalRayPhases v :=
        hPh.symm ▸ ⟨z.val,z.property,rfl⟩
      obtain ⟨j,hj⟩ := hz
      exact ⟨j,Subtype.ext (nodalPhase_injective nodes hMon hStart hEnd ((hb j).trans hj))⟩
  let e := Equiv.ofBijective b hB
  have hI (i : Fin m) : nodes i.castSucc ∈ Ico (0 : ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨hStart ▸ hMon.monotone (Fin.zero_le _),hEnd ▸ hMon i.isLt⟩
  have hJ (j : Fin q) : v j.castSucc ∈ Ico (0 : ℝ) (0+1) := by
    rw [zero_add]
    exact ⟨hV0 ▸ hV.monotone (Fin.zero_le _),hV1 ▸ hV j.isLt⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hReal (j : Fin q) : v j.castSucc = nodes (e j).val.castSucc :=
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hI (e j).val) (hJ j)).mp (hb j)).symm
  refine ⟨q,v,e,hq,hV,hV0,hV1,hPh,?_,hReal⟩
  intro i j hij
  change (e i).val.castSucc < (e j).val.castSucc
  apply hMon.lt_iff_lt.mp
  rw [← hReal i,← hReal j]
  exact hV hij

/-- The two fine sectors bordering a retained coarse sector lie inside
that sector. The incoming sector is the predecessor of the next
retained ray in the full circular order, including across the wrap. -/
public theorem retained_slit_neighbor_interval_bounds {m q : ℕ}
    {nodes : Fin (m+1) → ℝ} {v : Fin (q+1) → ℝ}
    (hM : StrictMono nodes) (hM0 : nodes 0 = 0) (hM1 : nodes (Fin.last m) = 1)
    (hV0 : v 0 = 0) (hV1 : v (Fin.last q) = 1) (β : Fin q → Fin m)
    (hβ : StrictMono β) (hRead : ∀ j, v j.castSucc = nodes (β j).castSucc) (j : Fin q) :
    let k := (finRotate m).symm (β (finRotate q j))
    nodes (β j).succ ≤ v j.succ ∧
      v j.castSucc ≤ nodes k.castSucc ∧ nodes k.succ = v j.succ := by
  intro k
  let _ : NeZero m := ⟨(β j).isLt.pos.ne'⟩
  have hV {a : Fin q} : a.val + 1 < q → v a.succ = nodes (β (finRotate q a)).castSucc := by
    intro ha
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero a.isLt.pos.ne'
    subst q
    rw [← hRead]
    congr 1
    rw [finRotate_of_lt (show a.val < l by omega)]
    rfl
  by_cases hj : j.val + 1 < q
  · let i := finRotate q j
    have hji : j < i := by
      change j < finRotate q j
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero j.isLt.pos.ne'
      subst q
      rw [finRotate_of_lt (show j.val < l by omega)]
      exact Nat.lt_succ_self _
    have hik := hβ hji
    have hi0 : β i ≠ 0 := Fin.ne_of_gt ((Fin.zero_le _).trans_lt hik)
    have hk : k.val = (β i).val - 1 := coe_finRotate_symm_of_ne_zero hi0
    have hEq : k.succ = (β i).castSucc := Fin.ext (by
      change k.val + 1 = (β i).val
      have := hik
      rw [hk]
      omega)
    rw [hV hj,hRead]
    exact ⟨hM.monotone (show (β j).succ ≤ (β i).castSucc from hik),
      hM.monotone (show (β j).castSucc ≤ k.castSucc from by change (β j).val ≤ k.val; omega),
      congrArg nodes hEq⟩
  · have hjLast : j.succ = Fin.last q := Fin.ext (by change j.val + 1 = q; omega)
    have hZero : (finRotate q j).val = 0 := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero j.isLt.pos.ne'
      subst q
      have he : j = Fin.last l := Fin.ext (by change j.val = l; omega)
      rw [he,finRotate_last]
      rfl
    have hi0 : (β (finRotate q j)).castSucc = 0 := by
      apply hM.injective
      rw [← hRead,hM0,show (finRotate q j).castSucc = 0 from Fin.ext hZero,hV0]
    have hk : k.succ = Fin.last m := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (β j).isLt.pos.ne'
      subst m
      have hBefore : (finRotate (l+1)).symm (0 : Fin (l+1)) = Fin.last l :=
        (Equiv.symm_apply_eq (finRotate (l+1))).2 (finRotate_last (n := l)).symm
      have hβ0 : β (finRotate q j) = 0 := Fin.castSucc_inj.mp hi0
      change ((finRotate (l+1)).symm (β (finRotate q j))).succ = _
      rw [hβ0,hBefore]
      rfl
    rw [hRead,hjLast,hV1,← hM1]
    refine ⟨hM.monotone (Fin.le_last _),hM.monotone ?_,congrArg nodes hk⟩
    change (β j).val ≤ k.val
    have hkv : k.val + 1 = m := congrArg Fin.val hk
    have := (β j).isLt
    omega

/-- A fine center lift maps to the coarse center lift whenever its actual
open angular bank is contained in that coarse bank. -/
public theorem MaterialSlitRadialBankBasis.forgetCuts_centerBankLift_eq
    {M : Type*} [TopologicalSpace M] [T2Space M] {A B : Set M} {x : M} {m q : ℕ}
    (P : MaterialSlitRadialBankBasis B x m) (Q : MaterialSlitRadialBankBasis A x q)
    (hBA : B ⊆ A)
    (hLocal : ∀ y : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A y.val ι))
    (i : Fin m) (j : Fin q) (hSub : P.bank P.radius i ⊆ Q.bank Q.radius j) :
    MaterialCutOpen.forgetCuts hBA hLocal (P.centerBankLift i) = Q.centerBankLift j := by
  let b := P.centerBankLift i
  let y := MaterialCutOpen.forgetCuts hBA hLocal b
  have hx : b.project.val ∈ Q.centeredFamily.banks.window := Q.centeredFamily.banks.mem_window
  have hb : b.side.IsOn (P.centeredFamily.banks.bank i) := by
    exact (MaterialBankGerm.isOn_ofBank_iff P.centeredFamily i).mpr
      (Eventually.of_forall fun _ h ↦ h)
  have hy : y.side.IsOn (Q.centeredFamily.banks.bank j) :=
    (MaterialCutOpen.forgetCuts_isOn_bank_iff hBA hLocal b Q.centeredFamily.banks hx j).mpr
      (MaterialBankGerm.isOn_mono hb hSub)
  have hProj : y.project.val = x := MaterialCutOpen.forgetCuts_project_val hBA hLocal b
  obtain ⟨k,hk⟩ := Q.centerBankLift_bijective.2 ⟨y,hProj⟩
  have hk' : Q.centerBankLift k = y := congrArg Subtype.val hk
  have hg : (Q.centerBankLift k).side.IsOn (Q.centeredFamily.banks.bank j) := by
    rw [hk']
    exact hy
  have hG := (MaterialBankGerm.ofBank Q.centeredFamily k).eq_of_isOn_centered_bank
    Q.centeredFamily j hg
  have he : k = j := (MaterialBankGerm.equivBank Q.centeredFamily).injective hG
  exact hk'.symm.trans (congrArg Q.centerBankLift he)

/-- Retaining rays in their cyclic order leaves exactly the two lifted
ports bordering each coarse angular bank. The fine lift on each port
is composed with the canonical forget-cuts map. -/
public theorem exists_retainedRadialPortLimitTable
    {M X : Type*} [TopologicalSpace M] [T2Space M] {A B : Set M} {x : M}
    {m q : ℕ} {l : Filter X} [NeBot l]
    (P : MaterialSlitRadialBankBasis B x m) (Q : MaterialSlitRadialBankBasis A x q)
    (hBA : B ⊆ A)
    (hLocal : ∀ y : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A y.val ι))
    (s : Finset (Fin m)) (β : Fin q ≃ ↥s) (hβ : StrictMono (fun j ↦ (β j).val))
    (hRead : ∀ j, Q.nodes j.castSucc = P.nodes (β j).val.castSucc)
    (hSame : Q.chart = P.chart ∧ Q.radius = P.radius ∧ Q.base = P.base)
    (after : Fin m → Bool) (u : Fin m × Bool → X → MaterialCutOpen B)
    (hOut : ∀ i, Tendsto (u (i,after i)) l (𝓝 (P.centerBankLift i)))
    (hIn : ∀ i, Tendsto (u (finRotate m i,!(after (finRotate m i)))) l
      (𝓝 (P.centerBankLift i))) :
    ∃ ports : Fin q × Bool ≃ {i : Fin m × Bool // i.1 ∈ s},
      (∀ j, (ports (j,false)).val = ((β j).val, after (β j).val) ∧
        (ports (j,true)).val = ((β (finRotate q j)).val,!(after (β (finRotate q j)).val))) ∧
      (∀ j b, Tendsto (MaterialCutOpen.forgetCuts hBA hLocal ∘ u (ports (j,b)).val) l
        (𝓝 (Q.centerBankLift j))) ∧
      ∀ (j : Fin q) (a : {i : Fin m × Bool // i.1 ∈ s}),
        Tendsto (MaterialCutOpen.forgetCuts hBA hLocal ∘ u a.val) l
          (𝓝 (Q.centerBankLift j)) ↔ a = ports (j,false) ∨ a = ports (j,true) := by
  let E : Fin q × Bool ≃ {i : Fin m × Bool // i.1 ∈ s} :=
    { toFun := fun a ↦ ⟨((β a.1).val,a.2),(β a.1).property⟩
      invFun := fun a ↦ (β.symm ⟨a.val.1,a.property⟩,a.val.2)
      left_inv := fun a ↦ Prod.ext (β.symm_apply_apply a.1) rfl
      right_inv := fun a ↦ Subtype.ext (Prod.ext (congrArg Subtype.val
        (β.apply_symm_apply ⟨a.val.1,a.property⟩)) rfl) }
  let T := (slitRadialBankPortEquiv (after ∘ Subtype.val ∘ β)).trans E
  have hTail (j : Fin q) :
      P.bank P.radius (β j).val ⊆ Q.bank Q.radius j ∧
      P.bank P.radius ((finRotate m).symm (β (finRotate q j)).val) ⊆ Q.bank Q.radius j := by
    obtain ⟨hl,hr,he⟩ := retained_slit_neighbor_interval_bounds P.strictMono_nodes P.first_node
      P.last_node Q.first_node Q.last_node (fun j ↦ (β j).val) hβ hRead j
    have hMono {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
        slitOpenRadialSector P.base P.radius a b ⊆ slitOpenRadialSector P.base P.radius c d := by
      apply image_mono
      exact Set.prod_mono Subset.rfl (Ioo_subset_Ioo hca hbd)
    simp only [MaterialSlitRadialBankBasis.bank,hSame.1,hSame.2.1,hSame.2.2]
    exact ⟨image_mono (hMono (hRead j).le hl),image_mono (hMono hr he.le)⟩
  have hT (j : Fin q) : (T (j,false)).val = ((β j).val, after (β j).val) ∧
        (T (j,true)).val = ((β (finRotate q j)).val,!(after (β (finRotate q j)).val)) :=
    ⟨rfl,rfl⟩
  have hLim (j : Fin q) (b : Bool) :
      Tendsto (MaterialCutOpen.forgetCuts hBA hLocal ∘ u (T (j,b)).val) l
        (𝓝 (Q.centerBankLift j)) := by
    have hc := MaterialCutOpen.continuous_forgetCuts hBA hLocal
    cases b
    · rw [(hT j).1,← P.forgetCuts_centerBankLift_eq Q hBA hLocal _ j (hTail j).1]
      exact (hc.tendsto _).comp (hOut (β j).val)
    · let k := (finRotate m).symm (β (finRotate q j)).val
      have hk : finRotate m k = (β (finRotate q j)).val := (finRotate m).apply_symm_apply _
      rw [(hT j).2,← hk,← P.forgetCuts_centerBankLift_eq Q hBA hLocal k j (hTail j).2]
      exact (hc.tendsto _).comp (hIn k)
  refine ⟨T,hT,hLim,fun j a ↦ ?_⟩
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,rfl⟩ := T.surjective a
    let _ : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
    have he := tendsto_nhds_unique (hLim i b) h
    have hj : i = j := Q.centerBankLift_bijective.1 (Subtype.ext he)
    subst i
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact hLim j false
    · exact hLim j true

end LeanGeometry.Ilmanen1995
