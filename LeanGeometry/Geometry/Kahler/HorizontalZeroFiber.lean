module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
public import Mathlib.Topology.Maps.Proper.Basic
import LeanGeometry.Geometry.Kahler.PrimitiveFiberDensityAtlas

/-! # The Kähler zero fiber of a holomorphic submersion

The fiber has the subtype topology, its complex atlas is induced from
adapted ambient charts, and its Kähler form is the pullback of the ambient
form along the inclusion.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function IsManifold
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "ZeroFiber(" Z ")" => {x // Z x = 0}

variable {n k d r : ℕ} {X M : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {Z : X → V(k)} {P : V(n) ≃L[ℂ] (V(k) × V(d))}

section Adapted
variable [ChartedSpace V(d) ZeroFiber(Z)] [IsManifold I(d) ω ZeroFiber(Z)]
  (A : Chart d ZeroFiber(Z) → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice Z 0 P (A e) e.val)

include hA in
/-- In an adapted chart the zero fiber inclusion is a complex affine map. -/
theorem contMDiff_zero_fiber_inclusion :
    ContMDiff I(d) I(n) ω (Subtype.val : ZeroFiber(Z) → X) := by
  intro p
  let e := achart V(d) p
  have hp : p ∈ e.val.source := mem_chart_source _ _
  have hx : p.val ∈ (A e).source := ((hA e).2.2.1 p).mp hp
  rw [contMDiffAt_iff_of_mem_maximalAtlas (subset_maximalAtlas e.property) (hA e).1 hp hx]
  refine ⟨continuous_subtype_val.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
  let F := fun t : V(d) ↦ P.symm (chartAt V(k) (0 : V(k)) 0, t)
  have hF : ContDiffAt ℂ ω F (e.val p) :=
    P.symm.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  apply hF.congr_of_eventuallyEq
  filter_upwards [e.val.open_target.eventually_mem (e.val.map_source hp)] with t ht
  change A e (e.val.symm t).val = F t
  have h := fiber_slice_value (hA e) (e.val.map_target ht)
  rw [e.val.right_inv ht] at h
  exact (P.symm_apply_apply _).symm.trans (congrArg P.symm h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [IsManifold I(d) ω ZeroFiber(Z)] in
/-- In an adapted chart, the coordinates of a map into the zero fiber are
the vertical components of the ambient coordinates. -/
theorem zero_fiber_chart_comp_contDiffAt {a : OpenPartialHomeomorph X V(n)}
    {g : Chart d ZeroFiber(Z)} (h : IsFiberSlice Z 0 P a g.val)
    {F : E → ZeroFiber(Z)} {v : E} (hg : F v ∈ g.val.source) (hF : ContinuousAt F v)
    (ha : ContDiffAt ℂ ω (a ∘ Subtype.val ∘ F) v) :
    ContDiffAt ℂ ω (g.val ∘ F) v := by
  have hc := (P.contDiff.contDiffAt.comp v ha).snd
  apply hc.congr_of_eventuallyEq
  filter_upwards [hF.eventually (g.val.open_source.eventually_mem hg)] with t ht
  exact h.2.2.2 (F t) ht

variable [TopologicalSpace M] [ChartedSpace V(r) M] [IsManifold I(r) ω M]

include hA in
/-- A map into the zero fiber is holomorphic when its composition with the
ambient inclusion is holomorphic. -/
theorem contMDiff_zero_fiber_lift {F : M → ZeroFiber(Z)}
    (hF : ContMDiff I(r) I(n) ω (Subtype.val ∘ F)) :
    ContMDiff I(r) I(d) ω F := by
  intro x
  let e := achart V(r) x
  let g := achart V(d) (F x)
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hg : F x ∈ g.val.source := mem_chart_source _ _
  have ha := ((hA g).2.2.1 (F x)).mp hg
  have hm := (contMDiffAt_iff_of_mem_maximalAtlas (subset_maximalAtlas e.property)
    (hA g).1 hx ha).mp (hF x)
  have hc : ContinuousAt F x := (Topology.IsInducing.subtypeVal (t := {x | Z x = 0})).continuousAt_iff.mpr hm.1
  rw [contMDiffAt_iff_of_mem_maximalAtlas (subset_maximalAtlas e.property)
    (subset_maximalAtlas g.property) hx hg]
  refine ⟨hc, ContDiffAt.contDiffWithinAt ?_⟩
  have ht : e.val x ∈ e.val.target := e.val.map_source hx
  have hInv := e.val.left_inv hx
  have hc' : ContinuousAt (F ∘ e.val.symm) (e.val x) :=
    (show ContinuousAt F (e.val.symm (e.val x)) from hInv.symm ▸ hc).comp (e.val.continuousAt_symm ht)
  have hm' := hm.2
  rw [modelWithCornersSelf_coe, range_id] at hm'
  exact zero_fiber_chart_comp_contDiffAt (hA g) (show F (e.val.symm (e.val x)) ∈ g.val.source by
    rw [hInv]; exact hg) hc' (contDiffWithinAt_univ.mp hm')

end Adapted

omit [ChartedSpace V(n) X] in
/-- If the squared coordinate norm is a nonzero multiple of a proper
potential, the zero fiber is compact. The norm in this formula is the
Euclidean norm, expressed as the sum of the squared coordinate norms. -/
theorem compactSpace_zero_fiber_of_proper_norm_sq {G : X → ℝ} {a : ℝ}
    (hG : IsProperMap G) (ha : a ≠ 0)
    (hZ : ∀ x, 2 * G x = a * ∑ i, ‖Z x i‖ ^ 2) :
    CompactSpace ZeroFiber(Z) := by
  have hz (x : X) : Z x = 0 ↔ G x = 0 := by
    constructor
    · intro hx
      have he := hZ x
      rw [hx] at he
      simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, mul_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at he
      exact he
    · intro hx
      have he := hZ x
      rw [hx, mul_zero] at he
      have hsum := (mul_eq_zero.mp he.symm).resolve_left ha
      ext i
      exact norm_eq_zero.mp (((Finset.sum_sq_eq_zero_iff Finset.univ _).mp hsum) i (Finset.mem_univ i))
  refine (isCompact_iff_compactSpace (s := {x | Z x = 0})).mp ?_
  have hset : {x | Z x = 0} = G ⁻¹' ({0} : Set ℝ) :=
    Set.ext fun x ↦ (hz x).trans mem_singleton_iff.symm
  rw [hset]
  exact hG.isCompact_preimage isCompact_singleton

variable [IsManifold I(n) ω X] [T3Space X]

/-- A nonempty zero fiber of a holomorphic submersion of a Kähler–Ricci
shrinker is a complex submanifold. The ambient Kähler form restricts to a
positive closed form, with the usual pairing along the differential of
the fiber inclusion. -/
theorem exists_shrinker_zero_fiber
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) (hZ : ContMDiff I(n) I(k) ω Z)
    (hsub : ∀ x, Surjective (mfderiv I(n) I(k) Z x)) (hzero : 0 ∈ range Z) :
    ∃ (c : ChartedSpace V(n - k) ZeroFiber(Z)) (P : V(n) ≃L[ℂ] (V(k) × V(n - k))),
      letI := c
      IsManifold I(n - k) ω ZeroFiber(Z) ∧
      ContMDiff I(n - k) I(n) ω (Subtype.val : ZeroFiber(Z) → X) ∧
      ∃ A : Chart (n - k) ZeroFiber(Z) → OpenPartialHomeomorph X V(n),
        (∀ e, IsFiberSlice Z 0 P (A e) e.val) ∧
        ∃ b : ↥(closedForms (n - k) ZeroFiber(Z)), IsPositiveForm b ∧
          ∀ (e : Chart (n - k) ZeroFiber(Z)) (g : Chart n X) (v : V(n - k)),
            v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
            ∀ u t : V(n - k), b.val e v ![u,t] = w.val g (g.val (e.val.symm v).val)
              ![fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v u,
                fderiv ℂ (fun q ↦ g.val (e.val.symm q).val) v t] := by
  obtain ⟨P₀, z, u, hu, c, hm, -, hatlas⟩ := submersion_fiber_atlas hZ hsub hzero
  let _ : ChartedSpace V(n - k) ZeroFiber(Z) := c
  let _ : IsManifold I(n - k) ω ZeroFiber(Z) := hm
  obtain ⟨A, hA⟩ := exists_adapted_fiber_chart_choice z u hatlas (fun x ↦ (hu x).2)
  exact ⟨c, P₀, hm, contMDiff_zero_fiber_inclusion A hA, A, hA,
    fiberMetric hs.positive.volume A hA f a, shrinker_fiberMetric_positive hs A hA,
    fun e g _ hv hg ↦ shrinker_fiberMetric_apply hs A hA e g hv hg⟩

end LeanGeometry.Kahler
