module

public import LeanGeometry.GMT.QValued.DLSComplexDescent
import LeanGeometry.GMT.QValued.DLSScalarLocality

/-! # Pointed isometries preserve vector gradient norms

After a Lipschitz map preserving all distances from each point in its
own neighborhood, the weak gradient of a Sobolev map has the same column
norms almost everywhere. The map need not be injective. This is used for
the passage from ordered root orbits to White coordinates in Lemma 3.12.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric TauCeti TopologicalSpace Bornology Filter
open scoped ENNReal RealInnerProductSpace NNReal
attribute [local instance] matchingMetric

variable {m n N Q : ℕ} {Ω : Opens (Source m)} {u : Source m → Source n}
  {G : Fin m → Source m → Source n} {b : Fin m → Source m → ℝ}
local notation "μ" => (volume.restrict (Ω : Set (Source m)))

private theorem vector_bound_of_tests (hG : DLSVectorGradient Ω 2 u G)
    (h : ∀ L : Source n → ℝ, LipschitzWith 1 L → DLSScalarBound Ω 2 (L ∘ u) b)
    (j : Fin m) : ∀ᵐ x ∂μ, ‖G j x‖ ≤ b j x := by
  let B := closedBall (0 : Source n) 1
  let : Nonempty B := ⟨⟨0,by simp [B]⟩⟩
  let T := denseSeq B
  have hT : DenseRange T := denseRange_denseSeq _
  have hdir (i : ℕ) : ∀ᵐ x ∂μ, ⟪(T i : Source n),G j x⟫ ≤ b j x := by
    let a : Source n := T i
    have ha : ‖a‖ ≤ 1 := by
      simpa only [B,mem_closedBall,dist_zero_right] using (T i).property
    let L := innerSL ℝ a
    have hl : LipschitzWith 1 L := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,← map_sub,dist_eq_norm,NNReal.coe_one,one_mul]
      exact (norm_inner_le_norm a _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
    have ht := h L hl
    obtain ⟨g,hg,hd,he⟩ := ht.2 j
    have hder := ((hG.2 j).2.clm_comp L).ae_eq (hd.line (by norm_num) ht.1 hg)
    filter_upwards [he,hder] with x hx hdx
    change L (G j x) = g x at hdx
    change L (G j x) ≤ _
    exact (le_abs_self _).trans (hdx.symm ▸ hx)
  filter_upwards [ae_all_iff.mpr hdir] with x hx
  obtain ⟨a,ha⟩ := dls_norm_witness (G j x)
  rw [← ha]
  exact hT.induction_on (p := fun t => ⟪(t : Source n),G j x⟫ ≤ b j x) a
    (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const) hx

private theorem transfer_test {φ : Source n → Source N} {s : Set (Source n)}
    (hs : ∀ a ∈ s, ∀ b ∈ s, dist (φ a) (φ b) = dist a b)
    {L : Source n → ℝ} (hL : LipschitzWith 1 L) :
    ∃ ψ : Source N → ℝ, LipschitzWith 1 ψ ∧ ∀ a ∈ s, L a = ψ (φ a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0,LipschitzWith.const' _,by simp⟩
  let : Nonempty s := hne.to_subtype
  have hφ : Function.Injective (s.domRestrict φ) := by
    intro a b h
    have he := hs a a.property b b.property
    change φ a = φ b at h
    rw [h,dist_self] at he
    exact Subtype.ext (dist_eq_zero.mp he.symm)
  have he := Function.leftInverse_invFun hφ
  have h : LipschitzOnWith 1 (fun x => L (Function.invFun (s.domRestrict φ) x).val)
      (range (s.domRestrict φ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [he,he]
    change _ ≤ _ * dist (φ a) (φ b)
    rw [hs a a.property b b.property]
    exact hL.dist_le_mul a b
  obtain ⟨ψ,hψ,hfix⟩ := h.extend_real
  refine ⟨ψ,hψ,fun a ha => ?_⟩
  have h' := hfix (mem_range_self (f := s.domRestrict φ) (⟨a,ha⟩ : s))
  dsimp only at h'
  rw [he] at h'
  exact h'

/-- A Lipschitz map preserving distances to each point locally also
preserves every weak partial norm. No global injectivity is assumed. -/
theorem DLSVectorGradient.pointed_isometry (hG : DLSVectorGradient Ω 2 u G)
    (hb : IsBounded (Ω : Set (Source m))) {φ : Source n → Source N}
    (hφ : LipschitzWith 1 φ)
    (hloc : ∀ a, ∃ δ > (0:ℝ), ∀ t, Dist.dist a t < δ → Dist.dist (φ a) (φ t) = Dist.dist a t) :
    ∃ H, DLSVectorGradient Ω 2 (φ ∘ u) H ∧ ∀ j, ∀ᵐ x ∂μ, ‖H j x‖ = ‖G j x‖ := by
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have htest {k : ℕ} {w : Source m → Source k} {W : Fin m → Source m → Source k}
      (hw : DLSVectorGradient Ω 2 w W) {L : Source k → ℝ} (hL : LipschitzWith 1 L) :
      DLSScalarBound Ω 2 (L ∘ w) (fun j x => ‖W j x‖) := by
    simpa only [Function.comp_def,NNReal.coe_one,one_mul] using hw.lipschitz_test hb hp hL
  have hi (i : Fin N) : LipschitzWith 1 (fun x => φ x i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (PiLp.dist_apply_le _ _ i).trans (hφ.dist_le_mul x y)
  have h (i : Fin N) := htest hG (hi i)
  choose g hg hd _ using fun i => (h i).2
  let H (j : Fin m) (x : Source m) : Source N := WithLp.toLp 2 (fun i => g i j x)
  have hH : DLSVectorGradient Ω 2 (φ ∘ u) H :=
    dls_vectorGradient_of_coordinates hp
      (fun i => ⟨(h i).1,fun j => ⟨hg i j,hd i j⟩⟩)
  refine ⟨H,hH,fun j => ?_⟩
  have h₁ : ∀ᵐ x ∂μ, ‖H j x‖ ≤ ‖G j x‖ := by
    apply vector_bound_of_tests (b := fun k x => ‖G k x‖) hH _ j
    intro L hL
    exact htest hG (by simpa only [one_mul] using hL.comp hφ)
  refine EventuallyLE.antisymm (f := fun x => ‖H j x‖) (g := fun x => ‖G j x‖) h₁ ?_
  apply vector_bound_of_tests (b := fun k x => ‖H k x‖) hG _ j
  intro L hL
  obtain ⟨s,hcov,hs⟩ := dls_countable_isometry_cover hloc
  choose ψ hψ he using fun k => transfer_test (hs k) hL
  exact (htest hG hL).of_countable_coincidence hb hp (fun k => htest hH (hψ k))
    (.of_forall fun x => by obtain ⟨k,hk⟩ := hcov (u x); exact ⟨k,he k _ hk⟩)



/-- Passing to unordered labels preserves distance from a fixed ordered
tuple in a sufficiently small neighborhood, even at collisions. -/
theorem forgetLabels_pointed_isometry {E : Type*} [NormedAddCommGroup E]
    (a : PiLp 2 (fun _ : Fin Q => E)) :
    ∃ δ > (0:ℝ), ∀ b, dist a b < δ → dist (forgetLabels a) (forgetLabels b) = dist a b := by
  have h := eventually_matchingDist_eq_pairingCost (x := a) (g := WithLp.ofLp)
    (f := forgetLabels) (fun _ => rfl) (PiLp.homeomorph 2 (fun _ : Fin Q => E)).continuous.continuousAt
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun b hb => ?_⟩
  rw [dist_comm,dist_comm a]
  exact hsub (show b ∈ ball a δ from mem_ball.mpr ((dist_comm b a).trans_lt hb))

end LeanGeometry.QValued
