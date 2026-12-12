module

public import LeanGeometry.GMT.QValued.DLSComplexFilling
public import LeanGeometry.GMT.QValued.DLSTheorem08
import LeanGeometry.GMT.QValued.DLSJoinTrace
import LeanGeometry.GMT.QValued.DLSTraceBall

/-! # DLS Proposition 3.10 on the planar unit disk

The angular energy is exactly additive under splitting into Sobolev
loops. An irreducible loop can be unrolled using Proposition 1.5, filled
as a single-valued map and rolled back using Lemma 3.12. Rejoining the
competitors and applying minimality gives the sharp constant Q.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "Ω" => (dlsUnitBall (Source 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q K L n : ℕ} {D D₁ D₂ : ℝ}

private theorem energy_selection {f : ℝ → Sym E Q} (hf : IsCircleSobolev 2 f) :
    ∃ u v : ℝ → Fin Q → E,
      (∀ t ∈ 𝓘, (List.ofFn (u t) : Multiset E) = (f t).val) ∧
      (∀ᵐ t ∂volume.restrict 𝓘, ∀ i, HasDerivAt (fun x => u x i) (v t i) t) ∧
      IntegrableOn (fun t => ∑ i, ‖v t i‖^2) 𝓘 := by
  have hL : 0 < 𝓛 := by positivity
  obtain ⟨_,hB⟩ := hf.2.2.2
  obtain ⟨F,g,hf',hc,_,_,_,hg,hs,hd⟩ := dls_interval_sobolev_selection hL hf.1 hB
  have he := eqOn_Icc_of_continuousOn_ae_eq hL hf.2.1 hc hf'
  refine ⟨g,fun t i => deriv (fun x => g x i) t,?_,?_,?_⟩
  · intro t ht
    rw [he ht,hg]
  · exact hd.mono fun t ht i => (ht.1 i).hasDerivAt
  · exact integrable_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hs i).2.2.aestronglyMeasurable).mp (hs i).2.2

/-- The angular energy splits even for summands which meet on the circle. -/
theorem HasCircleEnergy.add_of_split {f : ℝ → Sym E Q}
    {g : ℝ → Sym E K} {h : ℝ → Sym E L} (hf : IsCircleSobolev 2 f)
    (hg : HasCircleEnergy g D₁) (hh : HasCircleEnergy h D₂) (hc : K + L = Q)
    (he : ∀ t ∈ 𝓘, (g t).val + (h t).val = (f t).val) :
    HasCircleEnergy f (D₁ + D₂) := by
  subst Q
  obtain ⟨u,v,hu,hv,hi⟩ := energy_selection hg.1
  obtain ⟨w,z,hw,hz,hj⟩ := energy_selection hh.1
  have h := hf.energy_of_selection
    (u := fun t => Fin.append (u t) (w t)) (v := fun t => Fin.append (v t) (z t))
    (by
      intro t ht
      rw [List.ofFn_fin_append,← Multiset.coe_add,hu t ht,hw t ht,he t ht])
    (by
      filter_upwards [hv,hz] with t ht ht'
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [Fin.append_left]
        exact ht j
      · intro j
        simp only [Fin.append_right]
        exact ht' j)
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] at h
  rw [integral_add hi hj] at h
  rw [hg.unique (hg.1.energy_of_selection hu hv),hh.unique (hh.1.energy_of_selection hw hz)]
  exact h

variable [NeZero n] {g : ℝ → Sym (Source n) Q}

/-- Fill a single rolled-up loop. Its multiplicity is the precise
factor relating the two boundary energies in Lemma 3.12. -/
theorem IsCircleCover.planar_competitor {h : ℝ → Source n} (hh : IsCircleCover 2 g h)
    (hQ : 0 < Q) (hg : HasCircleEnergy g D) :
    ∃ (F : Source 2 → Sym (Source n) Q) (e : ℝ), HasDirichletEnergy 𝔹 F e ∧
      HasSobolevTrace Ω F F ∧ (∀ t ∈ 𝓘, F (dlsUnitCircle t) = g t) ∧ e ≤ Q * D := by
  have he := hg.unique (hh.energy hQ)
  obtain ⟨_,hp,_,ha,_,hd,hv⟩ := hh
  obtain ⟨ζ,G,hζ,ht,hb,hE⟩ := dls_planar_filling ha hp hd
  refine ⟨_,_,dls_lemma_3_12_columns hQ hζ,dls_lemma_3_12_trace hQ hζ ht,?_,?_⟩
  · intro t ht
    rw [Function.comp_apply,dlsUnitCircle,dlsPlane.symm_apply_apply,rollDisk_circle hQ]
    have hw : (fun i : Fin Q => (ζ ∘ dlsPlane) (Complex.exp
        ((dlsRootAngle i t:ℂ) * Complex.I))) = fun i => h (dlsRootAngle i t) :=
      funext fun i => hb _ (dlsRootAngle_mem i ht)
    apply Subtype.ext
    unfold rollCircle
    simp only [hw]
    exact hv t ht
  · have hq : (Q:ℝ) ≠ 0 := by positivity
    rw [he,← mul_assoc,one_div,mul_inv_cancel₀ hq,one_mul]
    exact hE

/-- A competitor for every W¹,² loop on the unit circle. -/
theorem dls_planar_competitor (hQ : 0 < Q) (hg : HasCircleEnergy g D) :
    ∃ (F : Source 2 → Sym (Source n) Q) (e : ℝ), HasDirichletEnergy 𝔹 F e ∧
      HasSobolevTrace Ω F F ∧ (∀ t ∈ 𝓘, F (dlsUnitCircle t) = g t) ∧ e ≤ Q * D := by
  induction Q using Nat.strong_induction_on generalizing D with
  | ind Q ih =>
    by_cases hs : IsCircleReducible 2 g
    · obtain ⟨K,L,hK,hL,hc,u,v,hu,hv,he⟩ := hs
      obtain ⟨D₁,hD₁⟩ := hu.energy
      obtain ⟨D₂,hD₂⟩ := hv.energy
      obtain ⟨F,e,hF,ht,hb,hle⟩ := ih K (by omega) hK hD₁
      obtain ⟨G,d,hG,ht',hb',hle'⟩ := ih L (by omega) hL hD₂
      obtain ⟨E,hE,hE'⟩ := HasDirichletEnergy.join_le («Ω» := Ω) hF hG isBounded_ball hc
      refine ⟨_,E,hE,ht.join ht' (IsDLSLipschitzDomain.ball _ _) isBounded_ball hF.1 hG.1 hc,?_,?_⟩
      · intro t ht
        apply Subtype.ext
        rw [dlsJoin_val,hb t ht,hb' t ht,he t ht]
      · rw [hg.unique (HasCircleEnergy.add_of_split hg.1 hD₁ hD₂ hc he),mul_add]
        exact hE'.trans (add_le_add
          (hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show K ≤ Q by omega)) hD₁.nonneg))
          (hle'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show L ≤ Q by omega)) hD₂.nonneg)))
    · obtain ⟨_,h,hc⟩ := (dls_circle_irreducible_iff hQ hg.1).mp ⟨hQ,hg.1,hs⟩
      exact hc.planar_competitor hQ hg


omit [NeZero n] in
theorem dlsUnitCircle_surj {x : Source 2} (hx : ‖x‖ = 1) :
    ∃ t ∈ 𝓘, dlsUnitCircle t = x := by
  refine ⟨dlsAngle (dlsPlane.symm x),Ioc_subset_Icc_self (dlsAngle_mem _),?_⟩
  have he := dlsPhase_dlsAngle (dlsPlane.symm x)
  rw [dlsPlane.symm.norm_map,hx,Complex.ofReal_one,one_mul] at he
  exact (congrArg dlsPlane he).trans (dlsPlane.apply_symm_apply x)

/-- DLS Proposition 3.10, inequality (3.19) for m = 2 on the unit disk. -/
theorem dls_proposition_3_10_unit_disk {f a : Source 2 → Sym (Source n) Q} {d : ℝ}
    (hQ : 0 < Q) (hm : IsDirMinimizing Ω f)
    (hf : HasDirichletEnergy 𝔹 f d) (ht : HasSobolevTrace Ω f a)
    (hg : HasCircleEnergy (a ∘ dlsUnitCircle) D) : d ≤ Q * D := by
  obtain ⟨F,e,hF,ht',hb,hle⟩ := dls_planar_competitor hQ hg
  obtain ⟨d',hd',hmin⟩ := hm
  rw [hf.unique hd']
  refine (hmin F e hF ?_).trans hle
  apply ((IsDLSLipschitzDomain.ball (n:=1) 0 1).sameTrace_iff isBounded_ball hF.1 hf.1 ht' ht).mpr
  filter_upwards [dls_ae_frontier Ω] with x hx
  change x ∈ frontier 𝔹 at hx
  rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hx
  obtain ⟨t,ht,rfl⟩ := dlsUnitCircle_surj hx
  exact hb t ht

end LeanGeometry.QValued
