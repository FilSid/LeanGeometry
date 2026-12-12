module

public import LeanGeometry.GMT.QValued.DLSEnergyDecayMorrey
public import LeanGeometry.GMT.QValued.DLSEnergyDecayPlanar
import LeanGeometry.GMT.QValued.DLSVariationLocal
import LeanGeometry.GMT.QValued.DLSJoin

/-! # Interior Hölder estimates from the radial differential inequality

For all centers in the interior ball use one common comparison radius,
the margin between the two radii. This gives the uniform growth bound
required by the local form of Morrey's estimate.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {α δ R : ℝ} {U : Opens (Source m)}
    {f : Source m → Sym (Source n) Q} {b : Fin m → Source m → ℝ}

private theorem energy_on_subball (hb : IsLeastSobolevBound U 2 f b)
    (hU : Bornology.IsBounded (U : Set (Source m))) (x : Source m) (r : ℝ)
    (hs : ball x r ⊆ (U : Set (Source m))) :
    (∫ z in ball x r, ∑ j, (b j z)^2) = dlsBallEnergy f x r := by
  have h : HasDirichletEnergy (ball x r) f (∫ z in ball x r, ∑ j, (b j z)^2) :=
    ⟨(hb.1.memMetric (by norm_num)).mono hs,b,
      hb.mono (U:=⟨ball x r,isOpen_ball⟩) hU (by norm_num) hs,rfl⟩
  exact h.unique h.1.hasBallEnergy

/-- DLS Theorem 3.9 from (3.23), at arbitrary center and scale. -/
theorem dls_holder_of_radial_inequality (m : ℕ) [NeZero m] (hα : 0 < α)
    (hδR : δ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n Q : ℕ} {c : Source m} {U : Opens (Source m)}
      {f : Source m → Sym (Source n) Q},
      MemMetricSobolev U 2 f → DLSRadialInequality U f α → ball c R ⊆ (U : Set (Source m)) →
      f =ᵐ[volume.restrict (ball c δ)] dlsEssentialRep f ∧
      ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
        matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * Real.sqrt (dlsBallEnergy f c R) * dist x y ^ α := by
  let s := R - δ
  let β := (m:ℝ) - 2 + 2*α
  have hs : 0 < s := sub_pos.mpr hδR
  obtain ⟨C,hC,h⟩ := dls_local_morrey m (δ:=δ) hα hs
  refine ⟨C * Real.sqrt ((s^β)⁻¹),by positivity,?_⟩
  intro n Q c U f hf hd hsub
  let V : Opens (Source m) := ⟨ball c R,isOpen_ball⟩
  have hV : MemMetricSobolev V 2 f := hf.mono hsub
  have hD := (hf.mono hsub).hasBallEnergy
  obtain ⟨b,hb,hb'⟩ := hD.2
  have hin (x : Source m) (hx : x ∈ ball c δ) : ball x s ⊆ ball c R := by
    intro z hz
    rw [mem_ball]
    dsimp [s] at hz
    linarith [mem_ball.mp hx,mem_ball.mp hz,dist_triangle z x c]
  let A := (s^β)⁻¹ * dlsBallEnergy f c R
  have hA : 0 ≤ A := mul_nonneg (by positivity) hD.nonneg
  have he : C * Real.sqrt A = C * Real.sqrt ((s^β)⁻¹) * Real.sqrt (dlsBallEnergy f c R) := by
    rw [show A = _ from rfl,Real.sqrt_mul (by positivity),mul_assoc]
  simp_rw [← he]
  apply h (U:=V) hb.1 hA hin
  intro x hx r hr hrs
  have hsx := hin x hx
  have hsr := (ball_subset_ball hrs).trans hsx
  have hE : dlsBallEnergy f x s ≤ dlsBallEnergy f c R := by
    rw [← energy_on_subball (U:=V) hb isBounded_ball _ _ hsx,hb']
    have hi : IntegrableOn (fun z => ∑ j, (b j z)^2) (ball c R) :=
      integrable_finsetSum _ fun j _ => (hb.1.1 j).1.integrable_sq
    exact setIntegral_mono_set hi (.of_forall fun z =>
      Finset.sum_nonneg fun j _ => sq_nonneg (b j z)) (Eventually.of_forall fun _ h => hsx h)
  rw [energy_on_subball (U:=V) hb isBounded_ball _ _ hsr]
  refine (dls_energy_decay hf hd (hsx.trans hsub) hr hrs).trans
    ((mul_le_mul_of_nonneg_left hE (by positivity)).trans (le_of_eq ?_))
  dsimp [A,β]
  rw [Real.div_rpow hr.le hs.le]
  ring

/-- DLS Theorem 3.9 in dimension two. The sharp exponent also yields
a Lipschitz representative when Q = 1. -/
theorem dls_theorem_3_9_planar (Q : ℕ) [NeZero Q] (hδ : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {c : Source 2}
      {f : Source 2 → Sym (Source n) Q},
      IsDirMinimizing ⟨ball c 1,isOpen_ball⟩ f →
      f =ᵐ[volume.restrict (ball c δ)] dlsEssentialRep f ∧
      ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
        matchingDist (dlsEssentialRep f x) (dlsEssentialRep f y) ≤
          C * Real.sqrt (dlsBallEnergy f c 1) * dist x y ^ (1 / (Q:ℝ)) := by
  have hQ := NeZero.pos Q
  obtain ⟨C,hC,h⟩ := dls_holder_of_radial_inequality 2
    (show 0 < 1 / (Q:ℝ) by positivity) hδ
  exact ⟨C,hC,fun {_} _ {_ _} hm =>
    h hm.sobolev (hm.planar_radial_inequality isBounded_ball) Subset.rfl⟩

end LeanGeometry.QValued
