module

public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

/-! # Contraction in positive homogeneous coordinates

For Xu–Zhang §4 the vertex belongs to the ambient cone, which may be
singular. Positive weights in inducing coordinates force the backward
orbits to converge there. A single local bound gives the same bounds
on all backward tails and a common starting time on compact subsets.
The construction of the homogeneous coordinates is a separate input.
-/

public section
namespace Flow

open Filter Set Topology

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] {ι : Y → Fin d → ℂ}
  {o : Y} {α : Fin d → ℝ}

private theorem scaled_tendsto {Z : Type*} {l : Filter Z} {τ : Z → ℝ} {u : Z → Fin d → ℂ}
    {q : Fin d → ℂ} (ht : Tendsto τ l atBot) (hu : Tendsto u l (𝓝 q))
    (hα : ∀ i, 0 < α i) :
    Tendsto (fun p i ↦ (Real.exp (α i * τ p) : ℂ) * u p i) l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have he := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (hα i)).mpr ht)
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp he
  simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul, Pi.zero_apply] using
    hc.mul (tendsto_pi_nhds.mp hu i)

section Regular

variable {X : Type*} [TopologicalSpace X] (Φ : Flow ℝ X) {j : X → Y}
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ x t i, ι (j (Φ t x)) i = (Real.exp (α i * t) : ℂ) * ι (j x) i)

include hι ho hα hscale

/-- Convergence of the backward regular orbit in the ambient cone. -/
theorem tendsto_vertex (x : X) : Tendsto (fun t ↦ j (Φ t x)) atBot (𝓝 o) := by
  rw [hι.tendsto_nhds_iff, ho]
  exact (scaled_tendsto tendsto_id (tendsto_const_nhds (x := ι (j x))) hα).congr
    (fun t ↦ funext fun i ↦ (hscale x t i).symm)

/-- A stationary regular point must be the vertex. The converse also holds
when the vertex is in the regular locus. -/
theorem stationary_iff_vertex (hinj : Function.Injective ι) (hj : Function.Injective j)
    (x : X) : (∀ t, Φ t x = x) ↔ j x = o := by
  constructor
  · intro h
    have ht := hι.tendsto_nhds_iff.mp (Φ.tendsto_vertex hι ho hα hscale x)
    simp only [Function.comp_def, h] at ht
    exact hinj (tendsto_nhds_unique tendsto_const_nhds ht)
  · intro h t
    apply hj
    apply hinj
    funext i
    rw [hscale, h, ho, Pi.zero_apply, mul_zero]

variable {φ : X → ℝ} {L C : ℝ}

/-- Local bounds on the regular values near the vertex apply along every
backward orbit, without assigning a value to φ at a singular vertex. -/
theorem bounds_of_homogeneous
    (hb : ∀ᶠ y in 𝓝 o, ∀ x, j x = y → φ x ∈ Icc L C) (x : X) :
    ∀ᶠ t in atBot, φ (Φ t x) ∈ Icc L C :=
  ((Φ.tendsto_vertex hι ho hα hscale x).eventually hb).mono fun _ h ↦ h _ rfl

/-- The starting time of the backward estimate can be chosen uniformly
for initial points in a compact part of the ambient cone. -/
theorem bounds_on_compact_of_homogeneous
    (hb : ∀ᶠ y in 𝓝 o, ∀ x, j x = y → φ x ∈ Icc L C)
    {K : Set Y} (hK : IsCompact K) :
    ∀ᶠ t in atBot, ∀ x, j x ∈ K → φ (Φ t x) ∈ Icc L C := by
  rw [hι.nhds_eq_comap] at hb
  obtain ⟨s, hs, hsub⟩ := mem_comap.mp hb
  rw [ho] at hs
  let S (p : ℝ × Y) := fun i ↦ (Real.exp (α i * p.1) : ℂ) * ι p.2 i
  have he : ∀ᶠ p in (atBot : Filter ℝ) ×ˢ (𝓝ˢ K), S p ∈ s := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro y _
    have ht : Tendsto S (atBot ×ˢ 𝓝 y) (𝓝 0) :=
      scaled_tendsto tendsto_fst (hι.continuous.continuousAt.tendsto.comp tendsto_snd) hα
    exact ht hs
  filter_upwards [he.curry] with t ht
  intro x hx
  have hh : S (t, j x) ∈ s := ht.self_of_nhdsSet _ hx
  have h : ι (j (Φ t x)) = S (t, j x) := funext (hscale x t)
  have hm : ι (j (Φ t x)) ∈ s := h.symm ▸ hh
  exact hsub (show j (Φ t x) ∈ ι ⁻¹' s from hm) _ rfl

end Regular

/-- In particular a closed invariant zero set missing the vertex is empty.
This applies to the ambient flow, including singular points. -/
theorem eq_empty_of_invariant_of_vertex_notMem (Ψ : Flow ℝ Y)
    (hι : IsInducing ι) (ho : ι o = 0) (hα : ∀ i, 0 < α i)
    (hscale : ∀ y t i, ι (Ψ t y) i = (Real.exp (α i * t) : ℂ) * ι y i)
    {S : Set Y} (hc : IsClosed S) (hi : IsInvariant Ψ S) (hne : o ∉ S) : S = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  apply hne
  exact hc.mem_of_tendsto (Ψ.tendsto_vertex (j := id) hι ho hα hscale x)
    (Eventually.of_forall fun t ↦ hi t hx)

end Flow
