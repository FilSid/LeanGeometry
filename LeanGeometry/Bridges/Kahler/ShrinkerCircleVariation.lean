module

public import LeanGeometry.Bridges.Kahler.ShrinkerCircleFlowCoordinates
public import LeanGeometry.Bridges.Kahler.ShrinkerFlowJacobian
public import LeanGeometry.Geometry.Kahler.CircleReductionVariation

/-! # Variation of the reduced form in a circle quotient chart

The complex flow coordinate straightens the Hamiltonian generator on the whole
coordinate domain. The two derivatives of the density potential can therefore be
evaluated on the section at each nearby level. The variation formula then applies
to the original Kähler form pulled back along the family of sections.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (m + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω X] {w : ↥(closedForms (m + 1) X)}
    [MulAction Circle X] [ContinuousSMul Circle X] {hw : IsPositiveForm w}
    {u : C^∞⟮𝓘(ℝ, Fin (m + 1) → ℂ), X; ℝ⟯}
    {hgen : ∀ (b : X) (q : Chart (m + 1) X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0}
    {t : ℝ} {x : hw.circleLevel u hgen t} (C : hw.CircleQuotientChart u hgen t x)

local notation "V" => (Fin m → ℂ)
local notation "W" => (Fin (m + 1) → ℂ)
local notation "M" => 𝓘(ℂ, W)
local notation "FunR" => C^∞⟮𝓘(ℝ, W), X; ℝ⟯
local notation "η" => (Pi.single 0 1 : W)

/-- The actual Kähler form on the level graph in transverse holomorphic coordinates. -/
@[expose] noncomputable def reducedForm (s : ℝ) (z : V) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  let σ := circleReductionFamily C.y s
  let Ω := (w.val C.q (C.coordMap (σ z))).compContinuousLinearMap (fderiv ℝ C.coordMap (σ z))
  Ω.compContinuousLinearMap (fderiv ℝ σ z)

/-- Real and imaginary time derivatives of the corrected potential throughout the
flow box, with the constant fixed by the moment equation. -/
theorem fderiv_pullbackReductionPotential (f : FunR) {a : ℝ}
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) {p : W} (hp : p ∈ C.coordDomain) :
    fderiv ℝ (pullbackReductionPotential w f C.q C.coordMap) p η = 0 ∧
    fderiv ℝ (pullbackReductionPotential w f C.q C.coordMap) p (Complex.I • η) =
      -2 * a * u (C.q.val.symm (C.coordMap p)) :=
  hw.fderiv_pullbackReductionPotential f u hhol hf hgen C.q C.coordMap
    (C.coordMap_mem_target hp) (C.coordMap_holomorphic hp) (C.isInvertible_fderiv_coordMap hp)
    ((C.isOpen_coordDomain.eventually_mem hp).mono fun _ h ↦ C.fderiv_coordMap_single h) (hm _)

/-- For a normalized Hamiltonian circle on a shrinker, differentiating the family of
reduced forms in the level variable gives twice the spatial `ddC` of the height. -/
theorem eventually_hasDerivAt_reducedForm [T3Space X] {f : FunR} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hhol : ∀ g : Circle, ContMDiff M M ω (fun b : X ↦ g • b))
    (hf : ∀ (g : Circle) (b : X), f (g • b) = f b)
    (hm : ∀ b, hw.momentOperator f a u b = 0) :
    ∀ᶠ p in 𝓝 (t, (0 : V)), HasDerivAt (fun r ↦ C.reducedForm r p.2)
      ((2 : ℝ) • localDDC (fun b ↦ C.y (p.1,b)) p.2) p.1 := by
  let P := pullbackReductionPotential w f C.q C.coordMap
  let Ω := fun p ↦ (w.val C.q (C.coordMap p)).compContinuousLinearMap (fderiv ℝ C.coordMap p)
  have hsec : ∀ᶠ p in 𝓝 (t, (0 : V)), circleReductionFamily C.y p.1 p.2 ∈ C.coordDomain ∧
      u (C.q.val.symm (C.coordMap (circleReductionFamily C.y p.1 p.2))) = p.1 :=
    C.eventually_coordMap_section
  filter_upwards [C.height, hsec.eventually_nhds] with ⟨s,z⟩ hy hsz
  have hp : circleReductionFamily C.y s z ∈ C.coordDomain := hsz.self_of_nhds.1
  have hP : ContDiffAt ℝ ∞ P (circleReductionFamily C.y s z) :=
    hw.pullbackReductionPotential_smooth f C.q C.coordMap (C.coordMap_mem_target hp)
      (C.coordMap_holomorphic hp) (C.isInvertible_fderiv_coordMap hp)
  refine hasDerivAt_circleReductionPullback (y := C.y) (P := P) hs.scale_pos.ne'
    (hy.1.of_le (by simp)) (hP.of_le (by simp)) ?_ Ω ?_
  · rw [nhds_prod_eq] at hsz
    refine hsz.curry.mono fun r hr ↦ hr.mono fun b hb ↦ ?_
    obtain ⟨h₁, h₂⟩ := C.fderiv_pullbackReductionPotential f hhol hf hm hb.1
    rw [hb.2, neg_mul, neg_mul] at h₂
    exact ⟨h₁, h₂⟩
  · have ht : Tendsto (fun r ↦ (r,z)) (𝓝 s) (𝓝 (s,z)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hsz] with r hr
    exact hs.localDDC_pullbackReductionPotential_eq C.q C.coordMap (C.coordMap_mem_target hr.1)
      (C.coordMap_holomorphic hr.1) (C.isInvertible_fderiv_coordMap hr.1)

end LeanGeometry.Kahler.IsPositiveForm.CircleQuotientChart
