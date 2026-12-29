module

public import LeanGeometry.KahlerRicciFlow.MetricLinearization

/-!
# A uniform positive neighborhood for the trial metrics of KAWA §3

Use the compact set of chart matrices and the unit sphere to choose
one neighborhood for all points, before testing bounded variations.
-/

public section

namespace KAWA

open Set Filter Matrix LeanGeometry
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem uniform_posDef {D : Set M} (hd : IsCompact D) (hpos : ∀ A ∈ D, A.PosDef) :
    ∃ r : ℝ, 0 < r ∧ ∀ A ∈ D, ∀ H : M, H.IsHermitian → ‖H‖ < r → (A + H).PosDef := by
  let f := fun p : M × M × V ↦ (star p.2.2 ⬝ᵥ ((p.2.1 + p.1) *ᵥ p.2.2)).re
  have hf : Continuous f :=
    Complex.continuous_re.comp (continuous_snd.snd.star.dotProduct
      ((continuous_snd.fst.add continuous_fst).matrix_mulVec continuous_snd.snd))
  have hsub : ({0} : Set M) ×ˢ (D ×ˢ Metric.sphere (0 : V) 1) ⊆ {p | 0 < f p} := by
    rintro ⟨H,A,v⟩ ⟨(rfl : H = 0),hA,hv⟩
    have hne : v ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero)
    change 0 < (star v ⬝ᵥ ((A + 0) *ᵥ v)).re
    rw [add_zero]
    exact (Complex.pos_iff.mp ((hpos A hA).dotProduct_mulVec_pos hne)).1
  obtain ⟨U,W,hU,_,hu,hw,hs⟩ := generalized_tube_lemma isCompact_singleton
    (hd.prod (isCompact_sphere (0 : V) 1)) (isOpen_lt continuous_const hf) hsub
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton (0 : M))))
  refine ⟨r,hr,fun A hA H hH hn ↦ ?_⟩
  have hh := (hpos A hA).isHermitian.add hH
  refine PosDef.of_dotProduct_mulVec_pos hh fun v hv ↦ ?_
  refine Complex.pos_iff.mpr ⟨?_,(Complex.conj_eq_iff_im.mp (star_hermitian_pairing hh v v)).symm⟩
  let d := ‖v‖⁻¹ • v
  have hd' : d ∈ Metric.sphere (0 : V) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
  have hp : 0 < (star d ⬝ᵥ ((A + H) *ᵥ d)).re :=
    hs (a := (H,A,d)) ⟨hb (by rwa [Metric.mem_ball,dist_zero_right]),hw ⟨hA,hd'⟩⟩
  have he : ‖v‖ • d = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  rw [← he, star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  exact mul_pos (norm_pos_iff.mpr hv) (mul_pos (norm_pos_iff.mpr hv) hp)

local notation "J" => Icc (0 : ℝ) 1
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {s : Finset X} {K : X → Set (Fin n → ℂ)} {α : ℝ} {e : X → Chart n X}
  {S : ℝ} {w : ℝ → ↥(closedForms n X)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "P" => ChartPoints s K

/-- The positivity constraint in the parabolic potential equation is stable
under a Hermitian perturbation with bounded entry lifts. The same neighborhood
works throughout the closed unit interval and all the compact subcharts. -/
theorem SmoothMetricFamily.eventually_posDef_add (hw : SmoothMetricFamily w S)
    (hS : 1 < S) (hp : ∀ t ∈ J, IsKahler (w t))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (e i).val.target)
    (B : P → E →L[ℝ] M)
    (hb : ∀ i j, ∃ L R : E →L[ℝ] ↥(chartPieces s K α), ∀ u p,
      (L u).val.1 p = (B p u i j).re ∧ (R u).val.1 p = (B p u i j).im)
    (hherm : ∀ (p : P) (u : E), (B p u).IsHermitian) :
    ∀ᶠ u in 𝓝 (0 : E), ∀ p : P,
      (metricMatrix (w p.2.val.1) (e p.1) p.2.val.2 + B p u).PosDef := by
  let A := fun i (p : ℝ × V) ↦ metricMatrix (w p.1) (e i) p.2
  let D := ⋃ i ∈ s, A i '' (J ×ˢ K i)
  have hd : IsCompact D := by
    apply s.finite_toSet.isCompact_biUnion
    intro i _
    exact (isCompact_Icc.prod (hK i).1).image_of_continuousOn
      ((hw (e i)).continuousOn.mono (prod_mono
        (fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hS⟩) (hK i).2))
  have hpos : ∀ F ∈ D, F.PosDef := by
    intro F hF
    obtain ⟨i,_,p,ht,rfl⟩ := mem_iUnion₂.mp hF
    exact metricMatrix_posDef (hp p.1 ht.1) (e i) ((hK i).2 ht.2)
  obtain ⟨r,hr,hball⟩ := uniform_posDef hd hpos
  have hval (g : ↥(chartPieces s K α)) (p : P) : ‖g.val.1 p‖ ≤ ‖g‖ :=
    (lp.norm_apply_le_norm ENNReal.top_ne_zero _ p).trans (le_max_left _ _)
  have hsmall : ∀ᶠ u in 𝓝 (0 : E), ∀ i j, ∀ p : P, ‖B p u i j‖ < r := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    obtain ⟨L,R,hLR⟩ := hb i j
    have hlt : ∀ᶠ u in 𝓝 (0 : E), ‖L u‖ + ‖R u‖ < r :=
      (L.continuous.norm.add R.continuous.norm).continuousAt.tendsto.eventually
        (gt_mem_nhds (by simpa using hr))
    filter_upwards [hlt] with u hu
    intro p
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [← (hLR u p).1, ← (hLR u p).2, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact (add_le_add (hval (L u) p) (hval (R u) p)).trans_lt hu
  filter_upwards [hsmall] with u hu
  intro p
  exact hball _ (mem_iUnion₂.mpr ⟨p.1,p.1.property,p.2,p.2.property,rfl⟩)
    (B p u) (hherm p u) ((Matrix.norm_lt_iff hr).mpr (fun i j ↦ hu i j p))

end KAWA
