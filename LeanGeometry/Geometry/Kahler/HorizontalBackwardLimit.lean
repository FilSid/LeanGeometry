module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardVertical
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransport
import Mathlib.Topology.Instances.Matrix

/-! # The antiholomorphic derivative along a contracting sequence

In holomorphic charts consider the differentials of symmetries of a
projection. Undoing their horizontal contraction gives maps converging
to an injection. If the antiholomorphic derivative at the limiting point
vanishes, then it vanishes at the initial point as well.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem tendsto_bar_mulVec {Q : V → M} {z : V} (hc : ContDiffAt ℝ 1 Q z)
    (hzero : ∀ v, wirtingerBar Q z v = 0)
    {x v u : ℕ → V} {v₀ u₀ : V} (hx : Tendsto x atTop (𝓝 z))
    (hv : Tendsto v atTop (𝓝 v₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun j ↦ wirtingerBar Q (x j) (v j) *ᵥ u j) atTop (𝓝 0) := by
  have hF : Continuous (fun t : (V →L[ℝ] M) × V × V ↦
      ((2 : ℂ)⁻¹ • (t.1 t.2.1 + Complex.I • t.1 (Complex.I • t.2.1))) *ᵥ t.2.2) := by
    have hf := continuous_fst (X := V →L[ℝ] M) (Y := V × V)
    have hv' : Continuous (fun t : (V →L[ℝ] M) × V × V ↦ t.2.1) := continuous_snd.fst
    have hI := continuous_const (X := (V →L[ℝ] M) × V × V) (y := Complex.I)
    have h2 := continuous_const (X := (V →L[ℝ] M) × V × V) (y := (2 : ℂ)⁻¹)
    exact (h2.smul ((hf.clm_apply hv').add
      (hI.smul (hf.clm_apply (hI.smul hv'))))).matrix_mulVec
        continuous_snd.snd
  have hd := (hc.continuousAt_fderiv one_ne_zero).tendsto.comp hx
  have h := hF.continuousAt.tendsto.comp (hd.prodMk_nhds (hv.prodMk_nhds hu))
  have he : wirtingerBar Q z v₀ *ᵥ u₀ = 0 := by rw [hzero, zero_mulVec]
  rw [← he]
  exact h

private theorem scaled_limit_injective {J : ℕ → V →L[ℝ] V} {K : V →L[ℝ] V}
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hK : Function.Injective K)
    (hk : ∀ u, Tendsto (fun j ↦ J j u) atTop (𝓝 (K u)))
    {v u : V}
    (h : Tendsto (fun j ↦ J j (r j • v + u)) atTop (𝓝 0))
    (h' : Tendsto (fun j ↦ (r j)⁻¹ • J j (r j • v + u)) atTop (𝓝 0))
    (hn : ∀ j, r j ≠ 0) : v + u = 0 := by
  have hu := (hr.smul (hk v)).add (hk u)
  have hu' : Tendsto (fun j ↦ J j (r j • v + u)) atTop (𝓝 (K u)) := by
    simpa only [zero_smul, zero_add, map_add, map_smul] using hu
  have eq : u = 0 := hK ((tendsto_nhds_unique hu' h).trans (map_zero K).symm)
  subst u
  have hv : Tendsto (fun j ↦ J j v) atTop (𝓝 0) := by
    simpa only [add_zero, map_smul, inv_smul_smul₀ (hn _)] using h'
  rw [add_zero]
  exact hK ((tendsto_nhds_unique (hk v) hv).trans (map_zero K).symm)

/-- Transport a vanishing derivative from the limit of holomorphic maps.
Here J is the sequence of differentials after undoing the horizontal
contraction in the source chart. Only pointwise convergence is used. -/
theorem IsPositiveForm.wirtingerBar_projection_eq_zero_of_tendsto (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hp : ∀ y ∈ e.val.target, let P := (metricMatrix w e y)⁻¹ * metricMatrix b e y
      P ^ 2 = P)
    {Q : V → M} {y : V} (hc : ContDiffAt ℝ 1 Q y) (hzero : ∀ v, wirtingerBar Q y v = 0)
    {F : ℕ → V → V} (hF : ∀ j, ContDiffAt ℂ 2 (F j) z)
    (hy : Tendsto (fun j ↦ F j z) atTop (𝓝 y))
    (he : ∀ j, ∀ᶠ x in 𝓝 z, let D := LinearMap.toMatrix' (fderiv ℂ (F j) x).toLinearMap
      let P := (metricMatrix w e x)⁻¹ * metricMatrix b e x
      D * P = Q (F j x) * D)
    {J : ℕ → V →L[ℝ] V} {K : V →L[ℝ] V}
    (hK : Function.Injective K) (hk : ∀ u, Tendsto (fun j ↦ J j u) atTop (𝓝 (K u)))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ j, r j ≠ 0)
    (hD : ∀ j (v : V), let P := (metricMatrix w e z)⁻¹ * metricMatrix b e z
      fderiv ℂ (F j) z v = J j (r j • (P *ᵥ v) + (v - P *ᵥ v))) :
    ∀ v, wirtingerBar (fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix b e x) z v = 0 := by
  let P := fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix b e x
  let A := wirtingerBar P z
  let D j := fderiv ℂ (F j) z
  obtain ⟨hd, ha⟩ := hw.wirtingerBar_projection b e hz hp
  have hlim (v : V) : Tendsto (fun j ↦ D j v) atTop (𝓝 (K (v - P z *ᵥ v))) := by
    have h := (hr.smul (hk (P z *ᵥ v))).add (hk (v - P z *ᵥ v))
    rw [zero_smul, zero_add] at h
    refine h.congr' (Eventually.of_forall fun j ↦ ?_)
    change _ = D j v
    rw [show D j v = _ from hD j v, map_add, map_smul]
  have hs (v : V) (hv : P z *ᵥ v = v) :
      Tendsto (fun j ↦ (r j)⁻¹ • D j v) atTop (𝓝 (K v)) := by
    refine (hk v).congr' (Eventually.of_forall fun j ↦ ?_)
    change _ = (r j)⁻¹ • D j v
    rw [show D j v = J j (r j • (P z *ᵥ v) + (v - P z *ᵥ v)) from hD j v,
      hv, sub_self, add_zero, map_smul, inv_smul_smul₀ (hn j)]
  have ht (v u : V) : ∀ᶠ j in atTop,
      D j (A v *ᵥ u) = wirtingerBar Q (F j z) (D j v) *ᵥ D j u := by
    filter_upwards [hy.eventually (hc.eventually (by simp))] with j hj
    exact wirtingerBar_intertwine hd (hj.differentiableAt one_ne_zero) (hF j) (he j) v u
  have hzA (v u : V) (h : P z *ᵥ v = v ∨ P z *ᵥ u = u) : A v *ᵥ u = 0 := by
    let a := A v *ᵥ u
    have hb := tendsto_bar_mulVec hc hzero hy (hlim v) (hlim u)
    have h₁ : Tendsto (fun j ↦ J j (r j • (P z *ᵥ a) + (a - P z *ᵥ a))) atTop (𝓝 0) := by
      exact hb.congr' ((ht v u).mono fun j hj ↦ hj.symm.trans (hD j a))
    have h₂ : Tendsto (fun j ↦ (r j)⁻¹ • D j a) atTop (𝓝 0) := by
      rcases h with h | h
      · refine (tendsto_bar_mulVec hc hzero hy (hs v h) (hlim u)).congr' ?_
        filter_upwards [ht v u] with j hj
        change _ = (r j)⁻¹ • D j (A v *ᵥ u)
        rw [hj]
        have heq (s : ℝ) (x t : V) : wirtingerBar Q x (s • t) = s • wirtingerBar Q x t := by
          rw [wirtingerBar, wirtingerBar, smul_comm Complex.I s, map_smul, map_smul,
            smul_comm Complex.I s, ← smul_add, smul_comm _ s]
        rw [heq, smul_mulVec]
      refine (tendsto_bar_mulVec hc hzero hy (hlim v) (hs u h)).congr' ?_
      filter_upwards [ht v u] with j hj
      change _ = (r j)⁻¹ • D j (A v *ᵥ u)
      rw [hj, mulVec_smul]
    have hx := scaled_limit_injective hr hK hk h₁
      (h₂.congr' (Eventually.of_forall fun j ↦ congrArg ((r j)⁻¹ • ·) (hD j a))) hn
    rwa [add_sub_cancel] at hx
  have him (v : V) : P z *ᵥ (P z *ᵥ v) = P z *ᵥ v := by
    rw [mulVec_mulVec, ← sq, show P z ^ 2 = P z from hp z hz]
  have hker (v : V) : P z *ᵥ (v - P z *ᵥ v) = 0 := by rw [mulVec_sub, him, sub_self]
  intro v
  refine Matrix.ext_iff_mulVec.mpr fun u ↦ ?_
  have hadd : A v = A (P z *ᵥ v) + A (v - P z *ᵥ v) := by
    have hs' (s t : V) : A (s + t) = A s + A t := by
      simp only [A, wirtingerBar, smul_add, map_add]
      exact add_add_add_comm _ _ _ _
    rw [← hs', add_sub_cancel]
  have hsum : u = P z *ᵥ u + (u - P z *ᵥ u) := (add_sub_cancel _ _).symm
  change A v *ᵥ u = _
  rw [zero_mulVec, hadd, add_mulVec, hzA _ _ (.inl (him v)), zero_add, hsum,
    mulVec_add, hzA _ _ (.inr (him u)), (ha _ _).2 (hker v) (hker u), add_zero]

end LeanGeometry.Kahler
