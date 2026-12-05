module

public import LeanGeometry.Ilmanen1995.NativeSphereFenchel
public import LeanGeometry.Ilmanen1995.RadialKernelExteriorCoarea
import all LeanGeometry.Ilmanen1995.CyclicPiecewiseFenchel
import all LeanGeometry.Ilmanen1995.FiniteBoundarySeams

/-! # The length measures of the actual Fenchel pieces and the exterior kernel coincide -/

namespace LeanGeometry.Ilmanen1995

open Function Set Filter MeasureTheory Topology
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1

/-- The physical material phase on an original unit interval. -/
@[expose] public def materialSpherePhasePiece {M κ : Type*} {L : Set M} {N : κ → ℕ}
    (β : κ → ℝ → ↥L) (i : Σ k, Fin (N k)) (t : ℝ) : M :=
  (β i.1 ((i.2.val : ℝ)+t)).val

set_option maxHeartbeats 550000 in
/-- The once-around material traces give disjoint open pieces and omit
only their finitely many actual endpoints. Material points, including
coincident ambient sheets, remain distinct throughout the comparison. -/
public theorem materialSpherePhasePiece_partition {M : Type*} [TopologicalSpace M] {L : Set M}
    [Finite (ConnectedComponents ↥L)] {N : ConnectedComponents ↥L → ℕ}
    (β : ConnectedComponents ↥L → ℝ → ↥L)
    (hTrace : ∀ k, 0 < N k ∧ InjOn (β k) (Ioc 0 (N k : ℝ)) ∧
      β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k}) :
    let c := materialSpherePhasePiece (N := N) β
    (∀ i, InjOn (c i) J°) ∧ Pairwise (Disjoint on fun i ↦ c i '' J°) ∧
      ∃ A : Set M, A.Finite ∧ L \ A ⊆ ⋃ i, c i '' J° := by
  intro c
  have hIoc (i : Σ k, Fin (N k)) {t : ℝ} (ht : t ∈ J°) :
      (i.2.val : ℝ)+t ∈ Ioc 0 (N i.1 : ℝ) := by
    have hi : (i.2.val : ℝ)+1 ≤ N i.1 := by exact_mod_cast i.2.isLt
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.2.val,ht.1],by linarith [ht.2]⟩
  have hLabel (i : Σ k, Fin (N k)) {t : ℝ} (ht : t ∈ J°) :
      ConnectedComponents.mk (β i.1 ((i.2.val : ℝ)+t)) = i.1 := by
    change β i.1 ((i.2.val : ℝ)+t) ∈ ConnectedComponents.mk ⁻¹' {i.1}
    rw [← (hTrace i.1).2.2]
    exact mem_image_of_mem (β i.1) (hIoc i ht)
  have hInj (i : Σ k, Fin (N k)) : InjOn (c i) J° := by
    intro t ht s hs he
    exact add_left_cancel ((hTrace i.1).2.1 (hIoc i ht) (hIoc i hs) (Subtype.ext he))
  refine ⟨hInj,?_,?_⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩ hne
    apply disjoint_left.mpr
    rintro x ⟨t,ht,htx⟩ ⟨s,hs,hsx⟩
    have he : β k ((i.val : ℝ)+t) = β l ((j.val : ℝ)+s) := Subtype.ext (htx.trans hsx.symm)
    have h₀ := hLabel ⟨k,i⟩ ht
    have h₁ := hLabel ⟨l,j⟩ hs
    have hkl : k = l := h₀.symm.trans ((congrArg ConnectedComponents.mk he).trans h₁)
    subst l
    have hParam := (hTrace k).2.1 (hIoc ⟨k,i⟩ ht) (hIoc ⟨k,j⟩ hs) he
    have hi : (i.val : ℝ)+t ∈ Ioo (i.val : ℝ) ((i.val : ℝ)+1) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hj : (i.val : ℝ)+t ∈ Ioo (j.val : ℝ) ((j.val : ℝ)+1) := by
      change (i.val : ℝ)+t = (j.val : ℝ)+s at hParam
      rw [hParam]
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact hne (congrArg (Sigma.mk k) (openIntegerSlab_unique hi hj))
  · let A := range (fun i : Σ k, Fin (N k+1) ↦ (β i.1 i.2.val).val)
    refine ⟨A,finite_range _,?_⟩
    rintro x ⟨hx,hxA⟩
    let z : ↥L := ⟨x,hx⟩
    let k := ConnectedComponents.mk z
    have hk : z ∈ β k '' Ioc 0 (N k : ℝ) := (hTrace k).2.2.symm ▸ (show
      z ∈ ConnectedComponents.mk ⁻¹' {k} from rfl)
    obtain ⟨s,hs,hz⟩ := hk
    have hs' : s ∈ Icc (0 : ℝ) (N k : ℝ) := ⟨hs.1.le,hs.2⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((boundarySlabs_cover (hTrace k).1).symm ▸ hs')
    have hi₀ : (i.val : ℝ) < s := lt_of_le_of_ne hi.1 (by
      intro he
      apply hxA
      refine ⟨⟨k,i.castSucc⟩,?_⟩
      exact congrArg Subtype.val (he.symm ▸ hz))
    have hi₁ : s < (i.val : ℝ)+1 := lt_of_le_of_ne hi.2 (by
      intro he
      apply hxA
      refine ⟨⟨k,i.succ⟩,?_⟩
      have he' : (i.succ.val : ℝ) = s := by simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one] using he.symm
      exact congrArg Subtype.val (he'.symm ▸ hz))
    refine mem_iUnion.mpr ⟨⟨k,i⟩,s-i.val,⟨by linarith,by linarith⟩,?_⟩
    change (β k ((i.val : ℝ)+(s-i.val))).val = x
    rw [add_sub_cancel]
    exact congrArg Subtype.val hz

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

set_option maxHeartbeats 750000 in
/-- Exterior coarea arclength is the sum of the speed measures of the
actual Fenchel phase pieces. This uses the very same material kernel as
the regular-cut Gauss–Bonnet theorem. -/
public theorem RadialCoareaKernel.exteriorSlice_eq_sum_spherePhase_arclength
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    {N : ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r) → ℕ}
    (β : ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r) → ℝ → ↥(S.position ⁻¹' Metric.sphere y r))
    [Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.sphere y r))]
    (hTrace : ∀ k, 0 < N k ∧ Continuous (β k) ∧ InjOn (β k) (Ioc 0 (N k : ℝ)) ∧
      β k '' Ioc 0 (N k : ℝ) = ConnectedComponents.mk ⁻¹' {k})
    (hPhaseC2 : ∀ i : Σ k, Fin (N k), ∀ j t, t ∈ J° →
      materialSpherePhasePiece β i t ∈ (S.charts j).source →
      ContDiffAt ℝ 2 ((S.charts j : M → Plane) ∘ materialSpherePhasePiece β i) t) :
    let c := materialSpherePhasePiece (N := N) β
    K.exteriorSlice r = Measure.sum fun i ↦ ((volume.restrict J°).withDensity
      (fun t ↦ ENNReal.ofReal ‖deriv (S.position ∘ c i) t‖)).map (c i) := by
  intro c
  have hf : Continuous (S.radialSmoothCoordinate y 1) :=
    (contDiff_smoothAnnularRadius (n := 1)).continuous.comp
      (continuous_const.smul (S.proper.continuous.sub continuous_const))
  have hFiber : S.radialSmoothCoordinate y 1 ⁻¹' {r} = S.position ⁻¹' Metric.sphere y r := by
    simpa only [one_mul] using S.radialSmoothCoordinate_fiber_eq_materialSphere y zero_lt_one hr
  have hc (i : Σ k, Fin (N k)) : Continuous (c i) := by
    have hShift : Continuous (fun t : ℝ ↦ (i.2.val : ℝ)+t) := continuous_const.add continuous_id
    exact continuous_subtype_val.comp ((hTrace i.1).2.1.comp hShift)
  obtain ⟨hInj,hDisj,A,hA,hCover⟩ := materialSpherePhasePiece_partition β
    (fun k ↦ ⟨(hTrace k).1,(hTrace k).2.2⟩)
  have hLevel (i : Σ k, Fin (N k)) (t : ℝ) : S.radialSmoothCoordinate y 1 (c i t) = r := by
    change c i t ∈ S.radialSmoothCoordinate y 1 ⁻¹' {r}
    rw [hFiber]
    exact (β i.1 ((i.2.val : ℝ)+t)).property
  have hCoord (i : Σ k, Fin (N k)) (j : ℕ) :
      ContDiffOn ℝ 1 (Prod.snd ∘ K.chart j ∘ c i) (J° ∩ c i ⁻¹' (K.chart j).source) := by
    intro t ht
    obtain ⟨m,hm⟩ := S.cover (c i t)
    let a := S.charts m
    let τ := a.symm.trans (K.chart j)
    have hz : a (c i t) ∈ τ.source :=
      ⟨a.map_source hm,show a.symm (a (c i t)) ∈ (K.chart j).source by
        rw [a.left_inv hm]
        exact ht.2⟩
    have hD := (K.to_product m j).contDiffAt (τ.open_source.mem_nhds hz)
    have hC := (hPhaseC2 i m t ht.1 hm).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    have hNear : ∀ᶠ s in 𝓝 t, c i s ∈ a.source :=
      (hc i).continuousAt.eventually (a.open_source.mem_nhds hm)
    apply ((hD.comp t hC).snd.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hNear] with s hs
    change (K.chart j (c i s)).2 = (K.chart j (a.symm (a (c i s)))).2
    rw [a.left_inv hs]
  have h := material_coarea_slice_eq_sum_open_arclength (S.radialSmoothCoordinate y 1)
    hf.measurable r (S.radialNormalizedPosition y 1) K.chart K.inverse K.first_read K.inverse_measurable
    K.inverse_read K.normalized_immersion (K.slice r) (K.slice_support r) (fun j ↦ K.slice_chart j r)
    (hFiber.symm ▸ hFull) c (fun _ ↦ 0) (fun _ ↦ 1) (fun i ↦ (hc i).continuousOn)
    (fun i ↦ (hc i).measurable) (fun i t _ ↦ hLevel i t) hInj hDisj A hA.countable
    (hFiber.symm ▸ hCover) hCoord
  rw [RadialCoareaKernel.exteriorSlice,ite_eq_left hr,h]
  simp only [radialNormalizedPosition,inv_one,one_smul,comp_def,deriv_sub_const]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
