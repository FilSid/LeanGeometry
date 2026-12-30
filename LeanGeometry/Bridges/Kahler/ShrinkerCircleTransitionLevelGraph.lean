module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranch
import TauCeti.Topology.IsLocalHomeomorph

/-! # Level representatives on overlaps of complex circle charts

The real product chart on the level recovers its height near every
representative, even away from the center of the transverse disk.
A complex-time coordinate change therefore determines both the change
of height and the real phase relating the representatives.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    {hw : IsPositiveForm w} {u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x x' : hw.circleLevel u hgen t}
    (C : hw.CircleQuotientChart u hgen t x)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "L" => (hw.circleLevel u hgen t)

/-- Throughout the transverse domain, nearby level points are represented by
the graph of the selected height, up to the real phase of the flow box. -/
theorem eventually_symm_height {z : E} (hz : z ∈ C.U) :
    ∀ᶠ b : L in 𝓝 (C.σ z), b.val ∈ C.box.target ∧ (C.box.symm b.val).2 ∈ C.U ∧
      C.y (t, (C.box.symm b.val).2) = (C.box.symm b.val).1.im ∧
      Circle.exp (C.box.symm b.val).1.re • C.σ (C.box.symm b.val).2 = b := by
  let f : Circle × E → L := fun p ↦ p.1 • C.σ p.2
  let r := Prod.map Circle.exp (id : E → E)
  have hr : IsLocalHomeomorph r :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.prodMap (Homeomorph.refl E).isLocalHomeomorph
  have hm : (𝓝 ((0 : ℝ), z)).map (f ∘ r) = 𝓝 (C.σ z) := by
    have ha : r (0, z) = (1, z) := by simp [r]
    have hb : f (1, z) = C.σ z := one_smul _ _
    rw [← Filter.map_map, hr.map_nhds_eq, ha,
      C.localHomeomorph.map_nhds_eq (x := (1, z)) ⟨rfl, hz⟩]
    exact congrArg 𝓝 hb
  rw [← hm, eventually_map]
  let P := fun p : ℝ × E ↦ ((p.1 : ℂ) + C.y (t, p.2) • Complex.I, p.2)
  have hP : ContinuousAt P (0, z) := by
    have hy : ContinuousAt (fun p : ℝ × E ↦ C.y (t, p.2)) (0, z) :=
      Tendsto.comp (C.smooth_height z hz).continuousAt
        (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto ((0 : ℝ), z)))
    exact ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).add
      (hy.smul continuousAt_const)).prodMk_nhds continuousAt_snd
  have hp : P (0, z) ∈ C.box.source := by simpa [P] using C.graph_mem z hz
  filter_upwards [hP.eventually (C.box.open_source.eventually_mem hp),
    (continuous_snd.tendsto ((0 : ℝ), z)).eventually (C.isOpen_U.eventually_mem hz)] with p hp' hz'
  have he : ((f ∘ r) p).val = C.box (P p) := by
    change Circle.exp p.1 • (C.σ p.2).val = _
    rw [C.σ_eq p.2 hz', ← C.F_eq hp']
    exact (C.translate p.1 (C.y (t, p.2) • Complex.I, p.2)).symm
  rw [he, C.box.left_inv hp']
  refine ⟨C.box.map_source hp', hz', ?_, ?_⟩
  · simp [P]
  · simp [P, Function.comp_apply, f, r]

variable (D : hw.CircleQuotientChart u hgen t x')

/-- A translation in the complex orbit coordinate changes the height by its
imaginary part and changes the chosen level representative by its real part.
This also identifies the quotient points and their ambient stabilizers. -/
theorem level_of_transition {z z' : E} {g : Circle}
    (hz : z ∈ C.U) (hz' : z' ∈ D.U) (hg : g • C.σ z = D.σ z')
    {A : E → E} {B : E → ℂ}
    (htr : ∀ᶠ p in 𝓝 (C.y (t, z) • Complex.I, z),
      D.box.symm (g • C.F p) = (p.1 + B p.2, A p.2)) :
    ∀ᶠ a in 𝓝 z, a ∈ C.U ∧ A a ∈ D.U ∧
      D.y (t, A a) = C.y (t, a) + (B a).im ∧
      g • C.σ a = Circle.exp (B a).re • D.σ (A a) ∧
      C.proj a = D.proj (A a) ∧
      stabilizer Circle (C.σ a) = stabilizer Circle (D.σ (A a)) := by
  have hs : Tendsto (fun a ↦ g • C.σ a) (𝓝 z) (𝓝 (D.σ z')) := by
    rw [← hg]
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    exact continuousAt_const.smul (continuous_subtype_val.continuousAt.comp
      (C.continuousOn.continuousAt (C.isOpen_U.mem_nhds hz)))
  have hy : ContinuousAt (fun a : E ↦ C.y (t, a)) z :=
    (C.smooth_height z hz).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hp : Tendsto (fun a : E ↦ (C.y (t, a) • Complex.I, a)) (𝓝 z)
      (𝓝 (C.y (t, z) • Complex.I, z)) :=
    (hy.smul continuousAt_const).prodMk_nhds tendsto_id
  filter_upwards [hs.eventually (D.eventually_symm_height hz'), hp.eventually htr,
    C.isOpen_U.eventually_mem hz] with a ha ht ha'
  have he : D.box.symm (g • (C.σ a).val) = (C.y (t, a) • Complex.I + B a, A a) := by
    rw [C.σ_eq _ ha']
    exact ht
  change _ ∧ (D.box.symm (g • (C.σ a).val)).2 ∈ D.U ∧
    D.y (t, (D.box.symm (g • (C.σ a).val)).2) = (D.box.symm (g • (C.σ a).val)).1.im ∧
    Circle.exp (D.box.symm (g • (C.σ a).val)).1.re •
      D.σ (D.box.symm (g • (C.σ a).val)).2 = g • C.σ a at ha
  rw [he] at ha
  have hph : g • C.σ a = Circle.exp (B a).re • D.σ (A a) := by simpa using ha.2.2.2.symm
  have hq : C.proj a = D.proj (A a) := by
    apply Quotient.sound
    apply orbitRel_apply.mpr
    exact ⟨g⁻¹ * Circle.exp (B a).re, by dsimp only; rw [mul_smul, ← hph, inv_smul_smul]⟩
  refine ⟨ha', ha.2.1, by simpa using ha.2.2.1, hph, hq, ?_⟩
  exact congrArg orbitStabilizer hq

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
