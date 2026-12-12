module

public import LeanGeometry.GMT.QValued.DLSIntervalMinimizer

/-! # Distance-probe traces and the interval Dirichlet problem

De Lellis–Spadaro, *Q-valued functions revisited*, arXiv:0803.0060v4,
Definitions 0.5–0.7 and Theorem 0.8 (pp. 3–4), Proposition 1.2 (p. 8).

For a Sobolev function on the open interval, a scalar trace is the pair of
endpoint values of the continuous representative on the closed interval.
Testing all scalar distances gives the trace of the unordered map. Integrals
and almost-everywhere equalities on the closed interval ignore both endpoints.
This permits arbitrary values at the endpoints of the original Sobolev data.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter
open scoped ENNReal
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ} {a b : ℝ} {p : ℝ≥0∞}
  {f g F : ℝ → Sym E Q} {A C : Sym E Q} {B D : ℝ → ℝ}

/-- DLS Definition 0.7 on an interval. For every test configuration T, the
scalar probe has the indicated endpoint traces. Its continuous representative
may depend on T. Sobolev membership is imposed separately. -/
@[expose] def HasIntervalTrace (a b : ℝ) (f : ℝ → Sym E Q) (A C : Sym E Q) : Prop :=
  ∀ T : Sym E Q, ∃ u : ℝ → ℝ, ContinuousOn u (Icc a b) ∧
    (fun x => matchingDist (f x) T) =ᵐ[volume.restrict (Icc a b)] u ∧
    u a = matchingDist A T ∧ u b = matchingDist C T

/-- Scalar-probe traces coincide with the endpoints of any continuous
representative. The two original pointwise values of f are irrelevant. -/
theorem hasIntervalTrace_iff (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (he : f =ᵐ[volume.restrict (Icc a b)] F) :
    HasIntervalTrace a b f A C ↔ F a = A ∧ F b = C := by
  have hcont (T : Sym E Q) : ContinuousOn (fun x => matchingDist (F x) T) (Icc a b) :=
    (LipschitzWith.dist_left T).continuous.comp_continuousOn hF
  have hprobe (T : Sym E Q) : (fun x => matchingDist (f x) T) =ᵐ[volume.restrict (Icc a b)]
      (fun x => matchingDist (F x) T) := he.fun_comp (fun s => matchingDist s T)
  constructor
  · intro h
    have hends (T : Sym E Q) : matchingDist (F a) T = matchingDist A T ∧
        matchingDist (F b) T = matchingDist C T := by
      obtain ⟨u,hu,heu,ha,hb⟩ := h T
      have hu' := eqOn_Icc_of_continuousOn_ae_eq hab (hcont T) hu ((hprobe T).symm.trans heu)
      exact ⟨(hu' (left_mem_Icc.mpr hab.le)).trans ha,
        (hu' (right_mem_Icc.mpr hab.le)).trans hb⟩
    exact ⟨eq_of_matchingDist_zero ((hends A).1.trans (matchingDist_self A)),
      eq_of_matchingDist_zero ((hends C).2.trans (matchingDist_self C))⟩
  · rintro ⟨rfl,rfl⟩ T
    exact ⟨_,hcont T,hprobe T,rfl,rfl⟩

/-- Changing the map on a null set preserves each admissible majorant. -/
theorem IsIntervalSobolevBound.congr (hB : IsIntervalSobolevBound a b p f B) (hab : a ≤ b)
    (he : f =ᵐ[volume.restrict (Icc a b)] g) : IsIntervalSobolevBound a b p g B := by
  refine ⟨hB.1,hB.2.1,fun T => ?_⟩
  obtain ⟨hf,d,hd,hw,hbound⟩ := hB.2.2 T
  have hp : (fun x => matchingDist (f x) T) =ᵐ[volume.restrict (Icc a b)]
      (fun x => matchingDist (g x) T) := he.fun_comp (fun s => matchingDist s T)
  refine ⟨hf.ae_eq hp,d,hd,?_,hbound⟩
  intro φ hφ hc hs
  rw [← hw φ hφ hc hs]
  simp only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [hp] with x hx using congrArg (· * deriv φ x) hx.symm

/-- In particular the intrinsic derivative and Dirichlet energy are unchanged
when passing to the continuous representative. -/
theorem IsLeastIntervalSobolevBound.congr (hB : IsLeastIntervalSobolevBound a b p f B)
    (hab : a ≤ b) (he : f =ᵐ[volume.restrict (Icc a b)] g) :
    IsLeastIntervalSobolevBound a b p g B :=
  ⟨hB.1.congr hab he,fun D hD => hB.2 D (hD.congr hab he.symm)⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence and uniqueness of the pair of traces, including p = 1 and p = ∞. -/
theorem IsIntervalSobolevBound.existsUnique_trace (hab : a < b) (hp : 1 ≤ p)
    (hB : IsIntervalSobolevBound a b p f B) :
    ∃! t : Sym E Q × Sym E Q, HasIntervalTrace a b f t.1 t.2 := by
  obtain ⟨F,he,hF,_⟩ := hB.exists_representative hab hp
  refine ⟨(F a,F b),(hasIntervalTrace_iff hab hF he).mpr ⟨rfl,rfl⟩,?_⟩
  intro t ht
  obtain ⟨ha,hb⟩ := (hasIntervalTrace_iff hab hF he).mp ht
  exact Prod.ext ha.symm hb.symm

/-- The minimizing representative has energy at most that of each Sobolev
competitor with the same traces, including discontinuous representatives. -/
theorem IsIntervalDirMinimizing.le_of_trace (hab : a < b) (hf : IsIntervalDirMinimizing a b f)
    (hB : IsLeastIntervalSobolevBound a b 2 f B) (ht : HasIntervalTrace a b g (f a) (f b))
    (hD : IsLeastIntervalSobolevBound a b 2 g D) :
    (∫ x in Icc a b, (B x)^2) ≤ ∫ x in Icc a b, (D x)^2 := by
  obtain ⟨G,he,hG,_⟩ := hD.1.exists_representative hab (by norm_num)
  obtain ⟨ha,hb⟩ := (hasIntervalTrace_iff hab hG he).mp ht
  obtain ⟨B',hB',hmin⟩ := hf.2
  have hsq : (fun x => (B x)^2) =ᵐ[volume.restrict (Icc a b)] (fun x => (B' x)^2) :=
    (hB.ae_eq hB').fun_comp (fun z : ℝ => z^2)
  rw [integral_congr_ae hsq]
  exact hmin G hG ha hb D (hD.congr hab.le he)

/-- Equivalence of the continuous-representative problem with the full
comparison over Sobolev classes prescribed after DLS Definition 0.7. -/
theorem isIntervalDirMinimizing_iff_trace_comparison (hab : a < b) :
    IsIntervalDirMinimizing a b f ↔
      ContinuousOn f (Icc a b) ∧
      ∃ B : ℝ → ℝ, IsLeastIntervalSobolevBound a b 2 f B ∧
        ∀ g : ℝ → Sym E Q, HasIntervalTrace a b g (f a) (f b) →
          ∀ D : ℝ → ℝ, IsLeastIntervalSobolevBound a b 2 g D →
            (∫ x in Icc a b, (B x)^2) ≤ ∫ x in Icc a b, (D x)^2 := by
  constructor
  · intro hf
    obtain ⟨B,hB,_⟩ := hf.2
    exact ⟨hf.1,B,hB,fun _ ht _ hD => hf.le_of_trace hab hB ht hD⟩
  · rintro ⟨hf,B,hB,hmin⟩
    refine ⟨hf,B,hB,fun g hg ha hb => ?_⟩
    exact hmin g ((hasIntervalTrace_iff hab hg EventuallyEq.rfl).mpr ⟨ha,hb⟩)

/-- DLS Theorem 0.8 on a bounded interval with arbitrary Sobolev data.
The minimizer attains the traces of g irrespective of its pointwise endpoints. -/
theorem dls_interval_dirichlet_of_sobolev (hab : a < b) (hg : IsIntervalSobolevBound a b 2 g D) :
    ∃ f : ℝ → Sym E Q, IsIntervalDirMinimizing a b f ∧ HasIntervalTrace a b g (f a) (f b) := by
  obtain ⟨⟨A,C⟩,ht,_⟩ := hg.existsUnique_trace hab (by norm_num)
  obtain ⟨f,hf,ha,hb⟩ := dls_interval_dirichlet_exists hab A C
  exact ⟨f,hf,by rw [ha,hb]; exact ht⟩

end LeanGeometry.QValued
