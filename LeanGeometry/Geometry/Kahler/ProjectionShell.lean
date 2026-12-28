module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Maps.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Projection cutoffs at a finite singular fibre

Isolate the chosen point of a finite singular fibre by a compact
neighbourhood. Its cutoff is constant near the point. On the remaining
compact shell the singular set stays uniformly away from the projected
centre, even after any of finitely many small perturbations. Pulling
back a small closed ball therefore gives a compact set in the regular
locus on which all transition terms can be estimated.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set Topology Metric
open scoped ContDiff

variable {X Y σ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite σ]
    {j : X → Y} {y : Y} {d n : ℕ}

/-- The radius and allowed perturbation size are uniform over the
finite parameter set. No properness of the projection is required. -/
theorem exists_regular_projection_radius (hj : IsOpenEmbedding j) {K : Set Y}
    (hK : IsCompact K) (u : σ → ℝ → Y → Fin n → ℂ)
    (hu : ∀ i, Continuous (Function.uncurry (u i)))
    (hsep : ∀ i, ∀ z ∈ K, z ∉ range j → u i 0 z ≠ u i 0 y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
      let C := K ∩ u i t ⁻¹' closedBall (u i t y) r
      C ⊆ range j ∧ IsCompact (j ⁻¹' C) := by
  have hclose : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), ∀ i, ∀ z ∈ K \ range j,
      q.2 < dist (u i q.1 z) (u i q.1 y) := by
    apply eventually_all.mpr
    intro i
    refine (hK.diff hj.isOpen_range).eventually_forall_of_forall_eventually ?_
    intro z hz
    have h₁ : Continuous (fun a : (ℝ × ℝ) × Y ↦ u i a.1.1 a.2) :=
      (hu i).comp (continuous_fst.fst.prodMk continuous_snd)
    have h₂ : Continuous (fun a : (ℝ × ℝ) × Y ↦ u i a.1.1 y) :=
      (hu i).comp (continuous_fst.fst.prodMk continuous_const)
    exact (isOpen_lt continuous_fst.snd (h₁.dist h₂)).eventually_mem
      (dist_pos.mpr (hsep i z hz.1 hz.2))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hclose
  obtain ⟨r, hr, hrB⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_mem_set.mpr hB).filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 ∧ r ∈ B).exists
  refine ⟨r, hr, ?_⟩
  filter_upwards [hA] with t ht
  intro i C
  have hsub : C ⊆ range j := by
    intro z hz
    by_contra h
    have hlt : r < dist (u i t z) (u i t y) :=
      hAB (a := (t, r)) ⟨ht, hrB⟩ i z ⟨hz.1, h⟩
    exact hlt.not_ge (mem_closedBall.mp hz.2)
  have hc : Continuous (u i t) :=
    (hu i).comp (continuous_const.prodMk continuous_id)
  exact ⟨hsub, hj.isInducing.isCompact_preimage'
    (hK.inter_right (isClosed_closedBall.preimage hc)) hsub⟩

private theorem exists_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {x : E} (hs : s ∈ 𝓝 x) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ s ∧ (∀ z, f z ∈ Icc (0 : ℝ) 1) ∧ ∀ᶠ z in 𝓝 x, f z = 1 := by
  obtain ⟨f, hsub, hc, hf, _, hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  let g := fun a : ℝ ↦ Real.smoothTransition (2 * a)
  have hg : ContDiff ℝ ∞ g := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul contDiff_id)
  have h₀ : g 0 = 0 := by simp [g]
  refine ⟨g ∘ f, hg.comp hf, hc.comp_left h₀, ?_,
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  · refine Subset.trans (closure_mono ?_) hsub
    exact fun z hz h ↦ hz ((congrArg g h).trans h₀)
  · have hn : 1 < 2 * f x := by rw [hx]; norm_num
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul
      hf.continuous)).eventually_mem hn] with z hz
    exact Real.smoothTransition.one_of_one_le (le_of_lt hz)

variable [T2Space Y] [LocallyCompactSpace Y] {p : Y → Fin d → ℂ}

/-- A finite singular fibre provides smooth ambient and target cutoffs.
Outside a compact regular set the first cutoff is locally constant
wherever the second is nonzero. -/
theorem exists_projection_cutoffs (hp : IsEmbedding p) (hj : IsOpenEmbedding j)
    {v : Y → Fin n → ℂ} (hfin : {z | z ∉ range j ∧ v z = v y}.Finite)
    (u : σ → ℝ → Y → Fin n → ℂ) (hu : ∀ i, Continuous (Function.uncurry (u i)))
    (h0 : ∀ i, u i 0 = v) :
    ∃ ζ : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      IsCompact (tsupport (ζ ∘ p)) ∧ (∀ z, ζ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ z in 𝓝 y, ζ (p z) = 1) ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
        ∃ (ρ : (Fin n → ℂ) → ℝ) (C : Set X),
          ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, ρ z ∈ Icc (0 : ℝ) 1) ∧
          (∀ᶠ z in 𝓝 y, ρ (u i t z) = 1) ∧ IsCompact C ∧
          ∀ x, x ∉ C → ρ (u i t (j x)) ≠ 0 →
            (∀ᶠ z in 𝓝 (j x), ζ (p z) = 1) ∨ (∀ᶠ z in 𝓝 (j x), ζ (p z) = 0) := by
  obtain ⟨D, hD, hyD, havoid⟩ := exists_compact_subset
    (hfin.sdiff (t := {y})).isClosed.isOpen_compl (x := y) (by simp)
  have hy := mem_interior_iff_mem_nhds.mp hyD
  rw [hp.isInducing.nhds_eq_comap] at hy
  obtain ⟨W, hW, hWD⟩ := mem_comap.mp hy
  obtain ⟨ζ, hζ, hc, hζW, hb, h₁⟩ := exists_bump hW
  have hyζ : ∀ᶠ z in 𝓝 y, ζ (p z) = 1 := hp.continuous.continuousAt.eventually h₁
  have hd : tsupport (ζ ∘ p) ⊆ D := (tsupport_comp_subset_preimage ζ hp.continuous).trans
    ((preimage_mono hζW).trans hWD)
  have hk := hD.of_isClosed_subset (isClosed_tsupport _) hd
  refine ⟨ζ, hζ, hc, hk, hb, hyζ, ?_⟩
  let K := tsupport (ζ ∘ p) \ interior {z | ζ (p z) = 1}
  have hsep (i : σ) (z : Y) (hz : z ∈ K) (hs : z ∉ range j) : u i 0 z ≠ u i 0 y := by
    rw [h0]
    intro he
    have hne : z ≠ y := by
      rintro rfl
      exact hz.2 (mem_interior_iff_mem_nhds.mpr hyζ)
    exact havoid (hd hz.1) ⟨⟨hs, he⟩, hne⟩
  obtain ⟨r, hr, he⟩ := exists_regular_projection_radius (K := K) hj
    (hk.diff isOpen_interior) u hu hsep
  filter_upwards [he] with t ht
  intro i
  obtain ⟨ρ, hρ, hρc, hρs, hρb, hρ₁⟩ := exists_bump (closedBall_mem_nhds (u i t y) hr)
  have hcont : Continuous (u i t) := (hu i).comp (continuous_const.prodMk continuous_id)
  refine ⟨ρ, _, hρ, hρc, hρb, hcont.continuousAt.eventually hρ₁, (ht i).2, ?_⟩
  intro x hx hn
  by_cases h : j x ∈ tsupport (ζ ∘ p)
  · left
    have h' : j x ∈ interior {z | ζ (p z) = 1} := by
      by_contra hi
      exact hx ⟨⟨h, hi⟩, hρs (subset_tsupport ρ hn)⟩
    exact mem_interior_iff_mem_nhds.mp h'
  · exact Or.inr (notMem_tsupport_iff_eventuallyEq.mp h)

end LeanGeometry.Kahler
