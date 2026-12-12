module

public import LeanGeometry.GMT.QValued.DLSApproxDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! # Approximate target chain rules in DLS Proposition 2.8 -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {x : Source m}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Source m → Sym E Q} {a : Fin Q → E} {L : Fin Q → Source m →L[ℝ] E}

  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem dls_density_one_univ (x : Source m) : DLSDensityOne univ x := by
  apply (dls_density_one_iff MeasurableSet.univ (mem_univ x)).mpr
  simp

theorem HasQFDerivAt.approx (h : HasQFDerivAt f a L x) : HasApproxQFDerivAt f a L x :=
  ⟨univ,dls_density_one_univ x,f,fun _ _ => rfl,h⟩

/-- DLS (1.16) at points of approximate differentiability. The formula
gives a derivative exactly when the output collision condition holds. -/
theorem HasApproxQFDerivAt.map_iff
    (hf : HasApproxQFDerivAt f a L x) {Ψ : Source m × E → F}
    {D : Fin Q → (Source m × E) →L[ℝ] F}
    (hΨ : ∀ i, HasFDerivAt Ψ (D i) (x,a i)) :
    HasApproxQFDerivAt (fun y => (f y).map (fun v => Ψ (y,v))) (fun i => Ψ (x,a i))
      (fun i => (D i).comp ((ContinuousLinearMap.id ℝ (Source m)).prod (L i))) x ↔
    ∀ i j, Ψ (x,a i) = Ψ (x,a j) →
      (D i).comp ((ContinuousLinearMap.id ℝ (Source m)).prod (L i)) =
        (D j).comp ((ContinuousLinearMap.id ℝ (Source m)).prod (L j)) := by
  refine ⟨fun h => (hasApproxQFDerivAt_iff.mp h).2.1, fun hc => ?_⟩
  obtain ⟨U,hU,g,he,hg⟩ := hf
  exact ⟨U,hU,_,fun y hy => congrArg (Sym.map (fun v => Ψ (y,v))) (he hy),hg.map hΨ hc⟩

/-- DLS (1.17) for approximate differentials and a symmetric function. -/
theorem HasApproxQFDerivAt.symmetric_comp (hf : HasApproxQFDerivAt f a L x)
    {G : (Fin Q → E) → F} {D : (Fin Q → E) →L[ℝ] F}
    (hsym : ∀ v (p : Equiv.Perm (Fin Q)), G (v ∘ p) = G v) (hG : HasFDerivAt G D a) :
    ∃ U, DLSDensityOne U x ∧ HasFDerivWithinAt (fun y => G (sheets (f y)))
      (D.comp (ContinuousLinearMap.pi L)) U x := by
  obtain ⟨U,hU,g,he,hg⟩ := hf
  refine ⟨U,hU,(hg.symmetric_comp hsym hG).hasFDerivWithinAt.congr ?_ ?_⟩
  · exact fun y hy => congrArg (fun z => G (sheets z)) (he hy)
  exact congrArg (fun z => G (sheets z)) (he hU.2.1)

private theorem zero_id_has_no_approx_derivative :
    ¬ ∃ (a : Fin 2 → Source 1) (L : Fin 2 → Source 1 →L[ℝ] Source 1),
      HasApproxQFDerivAt (fun t : Source 1 => unorderedTuple ![0,t]) a L 0 := by
  rintro ⟨a,L,U,hU,g,he,h⟩
  obtain ⟨hc,b,hb,hx,hd⟩ := hasQFDerivAt_iff_selection.mp h
  have pair (t : Source 1) (ht : t ∈ U) :
      b t 0 = 0 ∧ b t 1 = t ∨ b t 0 = t ∧ b t 1 = 0 := by
    have hp := Multiset.coe_eq_coe.mp (congrArg Subtype.val ((hb t).trans (he ht).symm))
    change (List.ofFn (b t)).Perm (List.ofFn ![0,t]) at hp
    simpa [List.ofFn_succ, List.perm_pair] using hp
  have hzero : b 0 0 = 0 ∧ b 0 1 = 0 := by simpa using pair 0 hU.2.1
  have hL : L 0 = L 1 := hc 0 1 (by rw [← hx, hzero.1, hzero.2])
  have hdif : HasFDerivAt (fun t => b t 0 - b t 1) (0 : Source 1 →L[ℝ] Source 1) 0 := by
    simpa only [Pi.sub_def,hL,sub_self] using (hd 0).sub (hd 1)
  have hsmall : ∀ᶠ t in 𝓝[U] (0 : Source 1), t = 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (hdif.isLittleO.bound (by norm_num : 0 < (1/2 : ℝ))).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    have hnorm : ‖b t 0 - b t 1‖ = ‖t‖ := by
      obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := pair t ht <;> simp [h₀,h₁]
    have hh : ‖t‖ ≤ (1/2 : ℝ) * ‖t‖ := by simpa [hzero.1,hzero.2,hnorm] using ht'
    exact norm_le_zero_iff.mp (by linarith)
  have hid : HasFDerivWithinAt (fun t => t) (0 : Source 1 →L[ℝ] Source 1) U 0 :=
    (hasFDerivAt_const (0 : Source 1) (0 : Source 1)).hasFDerivWithinAt.congr_of_eventuallyEq
      hsmall rfl
  have H := hU.uniqueDiff.eq (hasFDerivAt_id _).hasFDerivWithinAt hid
  obtain ⟨v,hv⟩ := exists_ne (0 : Source 1)
  exact hv (DFunLike.congr_fun H v)

/-- The outer map in DLS (1.16) can merge different sheets. Even a
constant two-valued input then need not have approximately differentiable image. -/
theorem dls_proposition_2_8_counterexample :
    let f : Source 1 → Sym ℝ 2 := fun _ => unorderedTuple ![0,1]
    let Ψ : Source 1 × ℝ → Source 1 := fun p => p.2 • p.1
    HasApproxQFDerivAt f ![0,1] (fun _ => 0) 0 ∧ Differentiable ℝ Ψ ∧
      ¬ ∃ (a : Fin 2 → Source 1) (L : Fin 2 → Source 1 →L[ℝ] Source 1),
        HasApproxQFDerivAt (fun t => (f t).map (fun v => Ψ (t,v))) a L 0 := by
  dsimp only
  refine ⟨HasQFDerivAt.approx (hasQFDerivAt_iff_selection.mpr ⟨fun _ _ _ => rfl,
    fun _ => ![0,1], fun _ => rfl, rfl, fun i => hasFDerivAt_const _ _⟩), by fun_prop, ?_⟩
  convert zero_id_has_no_approx_derivative using 1
  have hmap (t : Source 1) :
      (unorderedTuple ![(0:ℝ),1]).map (fun v => v • t) = unorderedTuple ![0,t] := by
    apply Subtype.ext
    simp [unorderedTuple,List.ofFn_succ,Sym.map]
  simp_rw [hmap]

end LeanGeometry.QValued
