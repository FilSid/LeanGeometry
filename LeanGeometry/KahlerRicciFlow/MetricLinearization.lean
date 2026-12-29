module

public import LeanGeometry.KahlerRicciFlow.ParabolicLinearization
public import LeanGeometry.KahlerRicciFlow.ChartForcing
import all LeanGeometry.KahlerRicciFlow.ChartForcing
import all LeanGeometry.KahlerRicciFlow.ShiftJets

/-!
# The derivative at a smooth trial metric on the closed unit cylinder

The base coefficients and their uniform determinant bound are constructed
from the metric. Only the variations require bounded linear realizations.
The inputs on each chart may differ on overlaps by the frame change.
-/

public section
namespace KAWA
open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff ENNReal ComplexOrder Matrix.Norms.Elementwise

local notation "J" => Icc (0 : ℝ) 1
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
variable (s : Finset X) (K : X → Set (Fin n → ℂ))

/-- Disjoint union of the compact coordinate cylinders. -/
abbrev ChartPoints := Σ i : ↥s, ↥(J ×ˢ K i)

/-- Before descent, a matrix entry is a separate function in each chart. -/
@[expose] noncomputable def chartPieces (α : ℝ) :=
  holderGraph
    (fun q : Σ i : ↥s, ↥(J ×ˢ K i) × ↥(J ×ˢ K i) ↦ (⟨q.1,q.2.1⟩ : ChartPoints s K))
    (fun q ↦ (⟨q.1,q.2.2⟩ : ChartPoints s K))
    (fun q ↦ (dist q.2.1.val.2 q.2.2.val.2 ^ 2 +
      |q.2.1.val.1 - q.2.2.val.1|) ^ (α/2))

variable {s K} {α : ℝ} {e : X → Chart n X} {S : ℝ} {w : ℝ → ↥(closedForms n X)}
local notation "P" => ChartPoints s K

private theorem piece_of_smooth (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1) (f : X → ℝ → V → ℝ)
    (hf : ∀ i, LocallySmoothOnProduct J (e i).val.target (f i)) :
    ∃ u : ↥(chartPieces s K α), ∀ p : P, u.val.1 p = f p.1 p.2.val.1 p.2.val.2 := by
  let C := ∑ i ∈ s, chartParabolicSize (K i) 0 α (f i)
  have hC : C < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro i _
    exact parabolicSize_finite (hK i).1 (fun r t _ ↦
      mixed_lipschitz (hf i) (e i).val.open_target (hK i).1 (hK i).2 r t) hα hl
  have h (i : ↥s) : chartParabolicSize (K i) 0 α (f i) ≤ C :=
    Finset.single_le_sum (f := fun j ↦ chartParabolicSize (K j) 0 α (f j))
      (fun _ _ ↦ zero_le) i.property
  simp_rw [size_zero] at h
  unfold chartPieces
  apply holderGraph.exists_of_bound (C := C.toReal) (fun p : P ↦ f p.1 p.2.val.1 p.2.val.2)
  · rintro ⟨i,p⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hC.ne).mp
      (iSup_le_iff.mp (le_trans le_self_add (h i)) p)
  · rintro ⟨i,p,q⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hC.ne).mp
      (iSup_le_iff.mp (iSup_le_iff.mp (le_trans le_add_self (h i)) p) q)

private theorem entries (hw : SmoothMetricFamily w S) (hS : 1 < S)
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hα : 0 < α) (hl : α < 1) (L : M →L[ℝ] ℝ) :
    ∃ u : ↥(chartPieces s K α), ∀ p : P,
      u.val.1 p = L (metricMatrix (w p.2.val.1) (e p.1) p.2.val.2) := by
  apply piece_of_smooth hK hα hl (fun i t z ↦ L (metricMatrix (w t) (e i) z))
  intro i
  have hi := (hw (e i)).comp (L.contDiff (n := ∞))
  have hsub : J ⊆ Ico 0 S := fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hS⟩
  intro t z ht hz
  obtain ⟨G,hG,he⟩ := hi t z (hsub ht) hz
  exact ⟨G,hG,he.filter_mono (nhdsWithin_mono _ (prod_mono_left hsub))⟩

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]

private theorem det_bound (hw : SmoothMetricFamily w S) (hS : 1 < S)
    (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : P,
      c ≤ (metricMatrix (w p.2.val.1) (e p.1) p.2.val.2).det.re := by
  let A := fun i (p : ℝ × V) ↦ metricMatrix (w p.1) (e i) p.2
  let D := ⋃ i ∈ s, A i '' (J ×ˢ K i)
  have hd : IsCompact D := by
    apply s.finite_toSet.isCompact_biUnion
    intro i _
    exact (isCompact_Icc.prod (hK i).1).image_of_continuousOn
      ((hw (e i)).continuousOn.mono (prod_mono
        (fun _ ht ↦ ⟨ht.1,ht.2.trans_lt hS⟩) (hK i).2))
  have hpos : ∀ B ∈ D, 0 < B.det.re := by
    intro B hB
    obtain ⟨i,_,p,ht,rfl⟩ := mem_iUnion₂.mp hB
    exact metricMatrix_det_pos (hp p.1 ht.1) (e i) ((hK i).2 ht.2)
  have hc : ContinuousOn (fun B : M ↦ B.det.re) D :=
    (Complex.continuous_re.comp (continuous_id (X := M)).matrix_det).continuousOn
  obtain ⟨c,hc,hb⟩ := hd.exists_forall_le' hc hpos
  exact ⟨c,hc,fun p ↦ hb _ (mem_iUnion₂.mpr ⟨p.1,p.1.property,p.2,p.2.property,rfl⟩)⟩

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Project a coordinate representative to the actual space-time point. -/
@[expose] noncomputable def chartPoint (e : X → Chart n X) (p : P) : X × ↥J :=
  ((e p.1).val.symm p.2.val.2,⟨p.2.val.1,p.2.property.1⟩)

/-- The overlap condition on a variation uses the actual Jacobian between
the charts. At a smooth Kähler family no separate uniform ellipticity,
lower determinant bound, or Hölder bound on its entries is required. -/
theorem SmoothMetricFamily.exists_strict_residual (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (hl : α < 1)
    (B : P → E →L[ℝ] M)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im)
    (htr : ∀ p q : P, chartPoint e p = chartPoint e q →
      let D := LinearMap.toMatrix' (fderiv ℂ ((e q.1).val ∘ (e p.1).val.symm) p.2.val.2).toLinearMap
      ∀ u, B p u = Dᴴ * B q u * D)
    (R : ↥(chartForcing s e K α)) (T : E →L[ℝ] ↥(chartForcing s e K α)) (I : E →L[ℝ] Z) :
    let A := fun p : P ↦ metricMatrix (w p.2.val.1) (e p.1) p.2.val.2
    ∃ (F : E → ↥(chartForcing s e K α) × Z) (D : E →L[ℝ] ↥(chartForcing s e K α) × Z),
      F 0 = (R,0) ∧ HasStrictFDerivAt F D 0 ∧
      (∀ u, (D u).2 = I u ∧ ∀ p : P, (D u).1.val.1 (chartPoint e p) =
        (T u).val.1 (chartPoint e p) - ((A p)⁻¹ * B p u).trace.re) ∧
      ∀ᶠ u in 𝓝 0, (F u).2 = I u ∧ ∀ p : P, 0 < (A p + B p u).det.re ∧
        (F u).1.val.1 (chartPoint e p) = R.val.1 (chartPoint e p) +
          ((T u).val.1 (chartPoint e p) - Real.log ((A p + B p u).det.re / (A p).det.re)) := by
  intro A
  have hπ : Function.Surjective (chartPoint (s := s) (K := K) e) := by
    rintro ⟨x,t⟩
    obtain ⟨i,hi,hx,hz⟩ := hc x
    exact ⟨⟨⟨i,hi⟩,⟨(t,(e i).val x),t.property,interior_subset hz⟩⟩,
      Prod.ext ((e i).val.left_inv hx) rfl⟩
  have ha (i j : Fin n) : ∃ u v : ↥(chartPieces s K α), ∀ p : P,
      u.val.1 p = (A p i j).re ∧ v.val.1 p = (A p i j).im := by
    let L : M →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj i)
    obtain ⟨u,hu⟩ := entries (s := s) hw hS hK hα hl (Complex.reCLM.comp L)
    obtain ⟨v,hv⟩ := entries (s := s) hw hS hK hα hl (Complex.imCLM.comp L)
    exact ⟨u,v,fun p ↦ ⟨hu p,hv p⟩⟩
  obtain ⟨c,hc',hd⟩ := det_bound (s := s) hw hS hp hK
  have hpos (p : P) : (A p).PosDef :=
    metricMatrix_posDef (hp _ p.2.property.1) (e p.1) ((hK p.1).2 p.2.property.2)
  refine exists_strict_parabolic_residual hπ A B hpos hc' hd ha hb ?_ R T I
  intro p q he
  refine ⟨_,?_,htr p q he⟩
  have hx : (e p.1).val.symm p.2.val.2 = (e q.1).val.symm q.2.val.2 :=
    congrArg Prod.fst he
  have ht : p.2.val.1 = q.2.val.1 := congrArg (fun x ↦ x.2.val) he
  have hz := (hK q.1).2 q.2.property.2
  have hm := metricMatrix_change (w p.2.val.1) (e p.1) (e q.1) ((hK p.1).2 p.2.property.2)
    (hx.symm ▸ (e q.1).val.map_target hz)
  dsimp only at hm
  rw [hx,(e q.1).val.right_inv hz] at hm
  unfold A
  rw [← ht]
  exact hm

end KAWA
