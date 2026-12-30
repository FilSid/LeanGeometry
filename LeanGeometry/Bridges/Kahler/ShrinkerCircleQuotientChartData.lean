module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleStabilizer
public import LeanGeometry.Bridges.Kahler.ShrinkerLevelSlice
public import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
import LeanGeometry.Topology.OrbitQuotientSlice
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Finite quotient charts on regular Hamiltonian circle reductions

The complex flow through a transverse disk gives a smooth section of the real level
by solving for the imaginary time. Shrink the disk so that the same holomorphic
flow coordinates apply all along the graph. The quotient by the linear stabilizer
action is homeomorphic to an open subset of the reduction, with isotropy preserved.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter Set MulAction KAWA
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
local notation "I" => 𝓘(ℂ, Fin n → ℂ)
local notation "J" => 𝓘(ℂ, ℂ × E)
local notation "H" => (stabilizer Circle x.val)
local notation "L" => (hw.circleLevel u hgen t)
local notation "Q" => (orbitRel.Quotient Circle L)

/-- A chart of the reduction centered at the orbit of `x`. The transverse action
is the actual stabilizer representation. The holomorphic flow coordinates and
real height specify the representatives of the chart on the Hamiltonian level. -/
structure CircleQuotientChart where
  finite : Finite H
  cyclic : IsCyclic H
  ρ : ContRepresentation ℂ H E
  injective : Function.Injective ρ
  q : Chart n X
  mem_source : x.val ∈ q.val.source
  F : ℂ × E → X
  F_zero : F 0 = x.val
  localDiffeomorph : IsLocalDiffeomorphAt J I ω F 0
  translate : ∀ (r : ℝ) (p : ℂ × E), F ((r : ℂ) + p.1, p.2) = Circle.exp r • F p
  box : OpenPartialHomeomorph (ℂ × E) X
  zero_mem_source : 0 ∈ box.source
  F_eq : EqOn F box box.source
  holomorphic : ContMDiffOn J I ω box box.source
  holomorphic_symm : ContMDiffOn I J ω box.symm box.target
  generator_on : ∀ p ∈ box.source, F p ∈ q.val.source ∧
    HasDerivAt (fun s : ℂ ↦ q.val (F (s, p.2))) (Complex.I • hw.chartGradient u q (q.val (F p))) p.1
  F_equivariant : ∀ p ∈ box.source, ∀ h : H, F (p.1, ρ h p.2) = h.val • F p
  y : ℝ × E → ℝ
  y_zero : y (t, 0) = 0
  height : ∀ᶠ p in 𝓝 (t, (0 : E)), ContDiffAt ℝ ∞ y p ∧
    u (F (y p • Complex.I, p.2)) = p.1 ∧ ∀ h : H, y (p.1, ρ h p.2) = y p
  unique_height : ∀ᶠ v in 𝓝 ((t, (0 : E)), (0 : ℝ)),
    u (F (v.2 • Complex.I, v.1.2)) = v.1.1 ↔ y v.1 = v.2
  σ : E → L
  σ_zero : σ 0 = x
  U : @SubMulAction H E (linearSliceAction ρ).toSMul
  isOpen_U : IsOpen (U : Set E)
  zero_mem_U : (0 : E) ∈ U
  smooth_height : ∀ z ∈ U, ContDiffAt ℝ ∞ y (t, z)
  invariant_height : ∀ z ∈ U, ∀ h : H, y (t, ρ h z) = y (t, z)
  graph_mem : ∀ z ∈ U, (y (t, z) • Complex.I, z) ∈ box.source
  σ_eq : ∀ z ∈ U, (σ z).val = F (y (t, z) • Complex.I, z)
  σ_equivariant : ∀ z ∈ U, ∀ h : H, σ (ρ h z) = h.val • σ z
  continuousOn : ContinuousOn σ U
  localHomeomorph : IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) ({1} ×ˢ (U : Set E))
  smul_eq_iff : ∀ z ∈ U, ∀ w ∈ U, ∀ g : Circle,
    g • σ z = σ w ↔ ∃ h : H, h.val = g ∧ ρ h z = w
  stabilizer_eq :
    letI := linearSliceAction ρ
    letI : SMul H E := (linearSliceAction ρ).toSMul
    ∀ z ∈ U, stabilizer Circle (σ z) = (stabilizer H z).map (H).subtype
  V : Set Q
  isOpen_V : IsOpen V
  mem_V : Quotient.mk (orbitRel Circle L) x ∈ V
  e :
    letI := linearSliceAction ρ
    letI : SMul H E := (linearSliceAction ρ).toSMul
    orbitRel.Quotient H U ≃ₜ V
  e_apply :
    letI := linearSliceAction ρ
    letI : SMul H E := (linearSliceAction ρ).toSMul
    ∀ z : U, (e (Quotient.mk (orbitRel H U) z) : Q) =
      Quotient.mk (orbitRel Circle L) (σ z.val)

namespace CircleQuotientChart

variable {hw u hgen t x} (C : hw.CircleQuotientChart u hgen t x)

/-- In complex time, the flow equation holds throughout a neighborhood of
the origin, including transverse parameters. -/
theorem generator : ∀ᶠ p in 𝓝 (0 : ℂ × E), C.F p ∈ C.q.val.source ∧
    HasDerivAt (fun s : ℂ ↦ C.q.val (C.F (s, p.2)))
      (Complex.I • hw.chartGradient u C.q (C.q.val (C.F p))) p.1 :=
  (C.box.open_source.eventually_mem C.zero_mem_source).mono C.generator_on

/-- The inverse flow coordinates recover the height and the transverse
parameter from each chosen representative. -/
theorem symm_σ {z : E} (hz : z ∈ C.U) :
    (C.σ z).val ∈ C.box.target ∧ C.box.symm (C.σ z).val = (C.y (t, z) • Complex.I, z) := by
  rw [C.σ_eq z hz, C.F_eq (C.graph_mem z hz)]
  exact ⟨C.box.map_source (C.graph_mem z hz), C.box.left_inv (C.graph_mem z hz)⟩

end CircleQuotientChart

/-- Assemble a reduction chart from a holomorphic flow box at a nonstationary
point with finite cyclic stabilizer. The slice can be chosen inside any given
neighborhood of zero. -/
theorem exists_circleQuotientChart_of_flow_box [T2Space X] [Finite H]
    (hcyc : IsCyclic H) (ρ : ContRepresentation ℂ H E) (hi : Function.Injective ρ)
    (q : Chart n X) (hx : x.val ∈ q.val.source)
    (hne : Complex.I • hw.chartGradient u q (q.val x.val) ≠ 0)
    (F : ℂ × E → X) (h0 : F 0 = x.val) (hF : IsLocalDiffeomorphAt J I ω F 0)
    (hd : ∀ᶠ p in 𝓝 (0 : ℂ × E), F p ∈ q.val.source ∧
      HasDerivAt (fun s : ℂ ↦ q.val (F (s, p.2)))
        (Complex.I • hw.chartGradient u q (q.val (F p))) p.1)
    (hact : ∀ᶠ v in 𝓝 (0 : ℂ × E), F v = Circle.exp v.1.re • F (v.1.im • Complex.I, v.2))
    (he : ∀ h : H, ∀ᶠ p in 𝓝 (0 : ℂ × E), F (p.1, ρ h p.2) = h.val • F p)
    (htr : ∀ (r : ℝ) (p : ℂ × E), F ((r : ℂ) + p.1, p.2) = Circle.exp r • F p)
    {W : Set E} (hW : W ∈ 𝓝 0) :
    ∃ C : hw.CircleQuotientChart u hgen t x, C.ρ = ρ ∧ C.F = F ∧ (C.U : Set E) ⊆ W := by
  have hder : HasDerivAt (fun s : ℂ ↦ q.val (F (s, 0)))
      (Complex.I • hw.chartGradient u q (q.val x.val)) 0 := by
    rw [← h0]
    exact hd.self_of_nhds.2
  obtain ⟨y, hy, hys, hyu, σ, hσ0, hσ, hσe, hloc⟩ :=
    hw.exists_circleLevel_slice u hgen t x H ρ q hx F h0 hF hder hne hact he
  -- Keep a single biholomorphic inverse along the whole graph.
  let b := hF.localInverse.symm
  have hb0 : 0 ∈ b.source := hF.localInverse_mem_target
  have hb : EqOn F b b.source := fun _ hp ↦
    (congrArg F (b.toPartialEquiv.left_inv hp).symm).trans
      (hF.localInverse_right_inv (b.toPartialEquiv.map_source hp))
  let B : Set (ℂ × E) := {p | (F p ∈ q.val.source ∧
    HasDerivAt (fun s : ℂ ↦ q.val (F (s, p.2)))
      (Complex.I • hw.chartGradient u q (q.val (F p))) p.1) ∧
    ∀ h : H, F (p.1, ρ h p.2) = h.val • F p}
  have hB : B ∈ 𝓝 0 := hd.and (eventually_all.mpr he)
  let box := b.toOpenPartialHomeomorph.restr B
  have hb' : 0 ∈ box.source := ⟨hb0, mem_interior_iff_mem_nhds.mpr hB⟩
  have hsub : box.source ⊆ B := fun _ hp ↦ interior_subset hp.2
  have hy' : ∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ ∞ y (t, z) ∧
      u (F (y (t, z) • Complex.I, z)) = t ∧ ∀ h : H, y (t, ρ h z) = y (t, z) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hys
  have hyt : Tendsto (fun z : E ↦ y (t, z)) (𝓝 0) (𝓝 0) := by
    rw [← hy]
    exact hys.self_of_nhds.1.continuousAt.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hgraph : Tendsto (fun z : E ↦ (y (t, z) • Complex.I, z)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul, Prod.mk_zero_zero, id_eq] using
      (hyt.smul (tendsto_const_nhds (x := Complex.I))).prodMk_nhds tendsto_id
  obtain ⟨a, ha, heqa⟩ := hloc (1, 0) rfl
  have ha' : ∀ᶠ z in 𝓝 (0 : E), (1, z) ∈ a.source :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (a.open_source.eventually_mem ha)
  -- The ambient circle is compact, so its action on the level is proper.
  let : ContinuousSMul Circle L :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let := TauCeti.properSMul_of_compactSpace Circle L
  let A : MulAction H E := linearSliceAction ρ
  let : SMul H E := A.toSMul
  let : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction ρ
  have hH : H = stabilizer Circle (σ 0) := by
    rw [hσ0, SubMulAction.stabilizer_of_subMul]
  have hfix (h : H) : h • (0 : E) = 0 := map_zero (ρ h)
  have hW' := ((hgraph.eventually (box.open_source.eventually_mem hb')).and hy').and
    ((hσ.and hσe).and ha')
  obtain ⟨U, ho, hu, hU, hc, hm, hs, V, hv, hxV, e, he'⟩ :=
    exists_orbitQuotientSlice H σ 0 hH hfix hσe hloc (inter_mem hW hW')
  rw [hσ0] at hxV
  have hbox (z : E) (hz : z ∈ U) := (hU hz).2.1
  have hsec (z : E) (hz : z ∈ U) := (hU hz).2.2
  have hlocal : IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • σ p.2) ({1} ×ˢ (U : Set E)) := by
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    change r = 1 at hr
    subst r
    exact ⟨a, (hsec z hz).2, heqa⟩
  refine ⟨{
    finite := inferInstance
    cyclic := hcyc
    ρ := ρ
    injective := hi
    q := q
    mem_source := hx
    F := F
    F_zero := h0
    localDiffeomorph := hF
    translate := htr
    box := box
    zero_mem_source := hb'
    F_eq := fun _ hp ↦ hb hp.1
    holomorphic := b.contMDiffOn_toFun.mono fun _ hp ↦ hp.1
    holomorphic_symm := b.contMDiffOn_invFun.mono fun _ hp ↦ hp.1
    generator_on := fun _ hp ↦ (hsub hp).1
    F_equivariant := fun _ hp ↦ (hsub hp).2
    y := y
    y_zero := hy
    height := hys
    unique_height := hyu
    σ := σ
    σ_zero := hσ0
    U := U
    isOpen_U := ho
    zero_mem_U := hu
    smooth_height := fun z hz ↦ (hbox z hz).2.1
    invariant_height := fun z hz ↦ (hbox z hz).2.2.2
    graph_mem := fun z hz ↦ (hbox z hz).1
    σ_eq := fun z hz ↦ (hsec z hz).1.1
    σ_equivariant := fun z hz ↦ (hsec z hz).1.2
    continuousOn := hc
    localHomeomorph := hlocal
    smul_eq_iff := hm
    stabilizer_eq := hs
    V := V
    isOpen_V := hv
    mem_V := hxV
    e := e
    e_apply := he' }, rfl, rfl, fun _ hz ↦ (hU hz).1⟩

end LeanGeometry.Kahler.IsPositiveForm
