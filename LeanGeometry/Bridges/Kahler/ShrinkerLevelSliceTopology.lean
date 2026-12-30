module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.IsLocalHomeomorph
import TauCeti.Topology.IsLocalHomeomorph

/-! # Local product with a circle orbit on the actual level

In an adapted chart, the real coordinate parametrizes the orbit and
the imaginary coordinate is the prescribed height of the level.
Dropping this height gives a local inverse to the action on a slice.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set Complex
open scoped Topology

private theorem localHomeomorphOn_of_inverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (g : Y → X) (x : X)
    (hl : ∀ᶠ a in 𝓝 x, ContinuousAt f a ∧ g (f a) = a)
    (hr : ∀ᶠ b in 𝓝 (f x), ContinuousAt g b ∧ f (g b) = b) :
    IsLocalHomeomorphOn f {x} := by
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hl
  obtain ⟨V, hv, hv', hy⟩ := mem_nhds_iff.mp hr
  let e : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun a ha ↦ ⟨ha.2, show g (f a) ∈ U by rw [(hu ha.1).2]; exact ha.1⟩
    map_target' := fun b hb ↦ ⟨hb.2, show f (g b) ∈ V by rw [(hv hb.1).2]; exact hb.1⟩
    left_inv' := fun _ ha ↦ (hu ha.1).2
    right_inv' := fun _ hb ↦ (hv hb.1).2
    open_source := isOpen_iff_mem_nhds.mpr fun a ha ↦
      inter_mem (ho.mem_nhds ha.1) ((hu ha.1).1.preimage_mem_nhds (hv'.mem_nhds ha.2))
    open_target := isOpen_iff_mem_nhds.mpr fun b hb ↦
      inter_mem (hv'.mem_nhds hb.1) ((hv hb.1).1.preimage_mem_nhds (ho.mem_nhds hb.2))
    continuousOn_toFun := fun _ ha ↦ (hu ha.1).1.continuousWithinAt
    continuousOn_invFun := fun _ hb ↦ (hv hb.1).1.continuousWithinAt }
  rintro _ rfl
  exact ⟨e, ⟨hx, hy⟩, rfl⟩

variable {E X : Type*} [TopologicalSpace E] [Zero E] [TopologicalSpace X] [MulAction Circle X]

/-- The germ of the circle action on the graph of a height is a local
homeomorphism into the invariant subspace cut out by that graph. -/
theorem isLocalHomeomorphOn_level_slice (S : SubMulAction Circle X) (σ : E → S)
    (F : ℂ × E → X) (hF : IsLocalHomeomorphOn F {0})
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • I, v.2))
    (y : E → ℝ) (hy : y 0 = 0) (hc : ∀ᶠ z in 𝓝 (0 : E), ContinuousAt y z)
    (hσ : ∀ᶠ z in 𝓝 (0 : E), (σ z : X) = F (y z • I, z))
    (hlev : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v ∈ S → y v.2 = v.1.im) :
    IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) {(1, 0)} := by
  obtain ⟨e, he, rfl⟩ := hF 0 rfl
  let P : ℝ × E → ℂ × E := fun p ↦ (p.1 + y p.2 • I, p.2)
  let Q : ℂ × E → ℝ × E := fun v ↦ (v.1.re, v.2)
  let f : ℝ × E → S := fun p ↦ Circle.exp p.1 • σ p.2
  let g : S → ℝ × E := fun a ↦ Q (e.symm a.val)
  have hp : P 0 = 0 := by simp [P, hy]
  have hP : ∀ᶠ p in 𝓝 (0 : ℝ × E), ContinuousAt P p := by
    filter_upwards [continuousAt_snd.eventually hc] with p h
    exact ((continuous_ofReal.continuousAt.comp continuousAt_fst).add
      ((h.comp continuousAt_snd).smul continuousAt_const)).prodMk_nhds continuousAt_snd
  have ht : Tendsto P (𝓝 0) (𝓝 0) := hp ▸ hP.self_of_nhds
  have hQ : Continuous Q := continuous_re.comp continuous_fst |>.prodMk continuous_snd
  have hQP (p : ℝ × E) : Q (P p) = p := by simp [P, Q]
  have hf : ∀ᶠ p in 𝓝 (0 : ℝ × E), (f p : X) = e (P p) := by
    filter_upwards [ht.eventually hact, continuousAt_snd.eventually hσ] with p ha hs
    change Circle.exp p.1 • (σ p.2 : X) = _
    rw [hs, ha]
    simp [P]
  have hf0 : (f 0 : X) = e 0 := hf.self_of_nhds.trans (congrArg e hp)
  have hleft : ∀ᶠ p in 𝓝 (0 : ℝ × E), ContinuousAt f p ∧ g (f p) = p := by
    filter_upwards [hP, ht.eventually (e.open_source.eventually_mem he), hf.eventually_nhds]
      with p hps hp' hpf
    constructor
    · apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      exact ((e.continuousAt hp').comp hps).congr_of_eventuallyEq hpf
    · change Q (e.symm (f p : X)) = p
      rw [hpf.self_of_nhds, e.left_inv hp', hQP]
  have hsymm : Tendsto (fun a : S ↦ e.symm a.val) (𝓝 (f 0)) (𝓝 0) := by
    have h : Tendsto (fun a : S ↦ a.val) (𝓝 (f 0)) (𝓝 (e 0)) := by
      rw [← hf0]
      exact continuous_subtype_val.continuousAt
    exact (e.tendsto_symm he).comp h
  have hright : ∀ᶠ a in 𝓝 (f 0), ContinuousAt g a ∧ f (g a) = a := by
    have ht' : Tendsto g (𝓝 (f 0)) (𝓝 0) := (hQ.tendsto 0).comp hsymm
    have ha0 : (f 0 : X) ∈ e.target := hf0 ▸ e.map_source he
    filter_upwards [hsymm.eventually hlev, ht'.eventually hf,
      continuous_subtype_val.continuousAt.eventually (e.open_target.eventually_mem ha0)]
      with a hl ha ha'
    refine ⟨hQ.continuousAt.comp ((e.symm.continuousAt ha').comp
      continuous_subtype_val.continuousAt), Subtype.ext ?_⟩
    have hy' := hl (by rw [e.right_inv ha']; exact a.property)
    have hPQ : P (g a) = e.symm a.val := by
      apply Prod.ext
      · change ((e.symm a.val).1.re : ℂ) + y (e.symm a.val).2 • I = _
        rw [hy', real_smul, re_add_im]
      · rfl
    exact ha.trans ((congrArg e hPQ).trans (e.right_inv ha'))
  have hprod : IsLocalHomeomorph (Prod.map Circle.exp (id : E → E)) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.prodMap (Homeomorph.refl E).isLocalHomeomorph
  have hcomp : IsLocalHomeomorphOn
      ((fun p : Circle × E ↦ p.1 • σ p.2) ∘ Prod.map Circle.exp id) {(0 : ℝ × E)} :=
    localHomeomorphOn_of_inverse f g 0 hleft hright
  simpa [show (0 : ℝ × E) = (0, 0) from rfl] using hcomp.of_comp_right hprod.isLocalHomeomorphOn

end LeanGeometry.Kahler
