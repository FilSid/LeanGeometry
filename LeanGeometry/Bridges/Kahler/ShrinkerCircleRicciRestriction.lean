module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleRicci
public import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import LeanGeometry.Topology.OrbitQuotientSlice

/-! # Uniformizing neighborhoods with level variation at every lift

A quotient chart specifies the nearby-level equation for its height only
near the central lift. Restrict the very same family to a smaller invariant
slice so the derivative and Ricci identity hold at every lift in the slice.
A marked point of an existing power chart can be kept when it belongs to
the smaller domain.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set MulAction Complex
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] (hw : IsPositiveForm w)
    (u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (I • hw.chartGradient u q (q.val b)) 0)
    {t : ℝ} {x : hw.circleLevel u hgen t}

local notation "V₀" => (Fin m → ℂ)
local notation "E" => (Fin (m + 1 - 1) → ℂ)
local notation "M" => 𝓘(ℂ, Fin (m + 1) → ℂ)
local notation "H" => (stabilizer Circle x.val)
local notation "L" => (hw.circleLevel u hgen t)

section Variation

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω
      (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0)

include hs hhol hf hm

namespace CircleQuotientChart

variable {hw u hgen} (C : hw.CircleQuotientChart u hgen t x)

/-- Shrinking the invariant domain preserves the section, the transverse action,
and the entire family of forms. The level derivative on the new chart applies
to every lift, including the lifts over branch points. -/
theorem exists_reducedRicci_restriction {W : Set V₀} (hW : W ∈ 𝓝 0) :
    ∃ C' : hw.CircleQuotientChart u hgen t x,
      (C'.U : Set E) ⊆ (C.U : Set E) ∩ W ∧ C'.ρ = C.ρ ∧ C'.σ = C.σ ∧
      C'.y = C.y ∧ C'.reducedForm = C.reducedForm ∧ C'.reducedRicci = C.reducedRicci ∧
      C'.ricciCorrection f = C.ricciCorrection f ∧
      ∀ z ∈ C'.U, HasDerivAt (fun r ↦ C'.reducedForm r z)
        ((2 : ℝ) • localDDC (fun b : V₀ ↦ C'.y (t,b)) z) t ∧
        C'.reducedRicci z = a • C'.reducedForm t z -
          (a * t) • deriv (fun r ↦ C'.reducedForm r z) t + localDDC (C'.ricciCorrection f) z := by
  let := C.finite
  let : ContinuousSMul Circle L :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let := TauCeti.properSMul_of_compactSpace Circle L
  let A : MulAction H E := linearSliceAction C.ρ
  let : SMul H E := A.toSMul
  let : ContinuousConstSMul H E := continuousConstSMul_linearSliceAction C.ρ
  have hH : H = stabilizer Circle (C.σ 0) := by
    rw [C.σ_zero, SubMulAction.stabilizer_of_subMul]
  have hfix (h : H) : h • (0 : E) = 0 := map_zero (C.ρ h)
  have heq : ∀ᶠ z in 𝓝 (0 : E), ∀ h : H, C.σ (h • z) = h.val • C.σ z :=
    (C.isOpen_U.eventually_mem C.zero_mem_U).mono C.σ_equivariant
  have hloc : IsLocalHomeomorphOn (fun p : Circle × E ↦ p.1 • C.σ p.2) {(1, 0)} :=
    C.localHomeomorph.mono (singleton_subset_iff.mpr ⟨rfl, C.zero_mem_U⟩)
  obtain ⟨U, ho, hu, hU, hc, hm', hs', Q, hv, hxQ, e, he⟩ :=
    exists_orbitQuotientSlice H C.σ 0 hH hfix heq hloc
      (inter_mem hW (C.eventually_reducedRicci_eq hs hhol hf hm))
  rw [C.σ_zero] at hxQ
  have hsub : (U : Set E) ⊆ (C.U : Set E) := fun _ hz ↦ (hU hz).2.1
  let C' : hw.CircleQuotientChart u hgen t x := { C with
    U := U
    isOpen_U := ho
    zero_mem_U := hu
    smooth_height := fun z hz ↦ C.smooth_height z (hsub hz)
    invariant_height := fun z hz ↦ C.invariant_height z (hsub hz)
    graph_mem := fun z hz ↦ C.graph_mem z (hsub hz)
    σ_eq := fun z hz ↦ C.σ_eq z (hsub hz)
    σ_equivariant := fun z hz ↦ C.σ_equivariant z (hsub hz)
    continuousOn := hc
    localHomeomorph := C.localHomeomorph.mono (prod_mono Subset.rfl hsub)
    smul_eq_iff := hm'
    stabilizer_eq := hs'
    V := Q
    isOpen_V := hv
    mem_V := hxQ
    e := e
    e_apply := he }
  exact ⟨C', fun _ hz ↦ ⟨hsub hz, (hU hz).1⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ hz ↦ (hU hz).2.2⟩

end CircleQuotientChart

/-- Every regular orbit has an actual quotient chart on which the full
level derivative and the Ricci identity hold throughout the domain. -/
theorem exists_circleQuotientChart_reducedRicci [FaithfulSMul Circle X] [PreconnectedSpace X]
    (t : ℝ) (hreg : TauCeti.IsRegularValue 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℝ) u t)
    (x : hw.circleLevel u hgen t) :
    ∃ C : hw.CircleQuotientChart u hgen t x, ∀ z ∈ C.U,
      HasDerivAt (fun r ↦ C.reducedForm r z)
        ((2 : ℝ) • localDDC (fun b : V₀ ↦ C.y (t,b)) z) t ∧
      C.reducedRicci z = a • C.reducedForm t z -
        (a * t) • deriv (fun r ↦ C.reducedForm r z) t + localDDC (C.ricciCorrection f) z := by
  obtain ⟨C⟩ := hw.nonempty_circleQuotientChart u hgen hhol t hreg x
  obtain ⟨C', -, -, -, -, -, -, -, h⟩ :=
    C.exists_reducedRicci_restriction hs hhol hf hm univ_mem
  exact ⟨C', h⟩

end Variation

namespace CircleQuotientChart.BranchPowerChart

private theorem exists_restriction_image {A Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {S U : Set A} {p : A → Y} {q : A → Z}
    (e : (p '' U) ≃ₜ (q '' U))
    (h : ∀ z : U, (e ⟨p z.val, mem_image_of_mem _ z.property⟩).val = q z.val)
    (hs : S ⊆ U) :
    ∃ e' : (p '' S) ≃ₜ (q '' S),
      ∀ z : S, (e' ⟨p z.val, mem_image_of_mem _ z.property⟩).val = q z.val := by
  let i := Set.inclusion (image_mono (f := p) hs)
  let j := Set.inclusion (image_mono (f := q) hs)
  have h₁ (y : p '' S) : (e (i y)).val ∈ q '' S := by
    obtain ⟨_, z, hz, rfl⟩ := y
    exact ⟨z, hz, (h ⟨z, hs hz⟩).symm⟩
  have h₂ (y : q '' S) : (e.symm (j y)).val ∈ p '' S := by
    obtain ⟨_, z, hz, rfl⟩ := y
    have he : (⟨p z, mem_image_of_mem _ (hs hz)⟩ : p '' U) =
        e.symm ⟨q z, mem_image_of_mem _ (hs hz)⟩ :=
      e.eq_symm_apply.mpr (Subtype.ext (h ⟨z, hs hz⟩))
    exact ⟨z, hz, congrArg Subtype.val he⟩
  let e' : (p '' S) ≃ₜ (q '' S) := {
    toFun := fun y ↦ ⟨_, h₁ y⟩
    invFun := fun y ↦ ⟨_, h₂ y⟩
    left_inv := fun y ↦
      Subtype.ext (congrArg (fun b : p '' U ↦ b.val) (e.symm_apply_apply (i y)))
    right_inv := fun y ↦
      Subtype.ext (congrArg (fun b : q '' U ↦ b.val) (e.apply_symm_apply (j y)))
    continuous_toFun := (e.continuous.comp (continuous_inclusion _)).subtype_val.subtype_mk _
    continuous_invFun := (e.symm.continuous.comp (continuous_inclusion _)).subtype_val.subtype_mk _ }
  exact ⟨e', fun z ↦ h ⟨z.val, hs z.property⟩⟩

variable {hw u hgen} {C : hw.CircleQuotientChart u hgen t x}
    {D : Submodule ℂ (Fin m → ℂ)} (P : C.BranchPowerChart D)

/-- Restrict a power chart around a marked lift to an invariant open
subdomain. The original reflection coordinates and all sheet identifications
on this intersection are retained. -/
theorem exists_restriction {W : Set V₀} (ho : IsOpen W)
    (hi : ∀ (g : linearFixingSubgroup C.ρ D) (b : V₀), b ∈ W → C.ρ g.val b ∈ W)
    {z : V₀} (hz : z ∈ P.U ∩ W) :
    ∃ P' : C.BranchPowerChart D, z ∈ P'.U ∧ P'.U = P.U ∩ W ∧ P'.B = P.B := by
  let := C.finite
  have hS : IsOpen (P.U ∩ W) := P.isOpen_U.inter ho
  have hsub : P.U ∩ W ⊆ (C.U : Set E) := inter_subset_left.trans P.subset
  have hp : IsOpenMap ((P.U ∩ W).domRestrict C.proj) :=
    C.isOpenMap_proj.comp (hS.isOpenMap_inclusion hsub)
  have hoi : IsOpen (C.proj '' (P.U ∩ W)) := by rw [← range_domRestrict]; exact hp.isOpen_range
  obtain ⟨e, he⟩ := exists_restriction_image P.e P.e_proj
    (show P.U ∩ W ⊆ P.U from inter_subset_left)
  exact ⟨⟨P.B, P.U ∩ W, hS, hsub, fun g b hb ↦ ⟨P.invariant g b hb.1, hi g b hb.2⟩,
    fun g b hb hgb ↦ P.isolated g b hb.1 hgb.1, hoi, P.B.isOpenMap_powerMap _ hS, e, he⟩,
    hz, rfl, rfl⟩

end CircleQuotientChart.BranchPowerChart
end LeanGeometry.Kahler.IsPositiveForm
