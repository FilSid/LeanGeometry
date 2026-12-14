module

public import LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import LeanGeometry.Ilmanen1995.MaterialMeanCurvature
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.FinCases

/-! # Native flow charts from a smooth immersed mean curvature flow -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction of a jointly smooth material map to any time in its
smoothness domain is smooth, including when the material is empty. -/
public theorem contMDiff_nativeFlowSlice {I : Set ℝ} {F : ℝ × M → E}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (s : ℝ) (hs : s ∈ I) : ContMDiff IP 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x)) := by
  have hIn : ContMDiff IP ((IR).prod IP) ∞ (fun x : M ↦ (s,x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact hF.comp_contMDiff hIn (fun x ↦ ⟨hs,mem_univ x⟩)

/-- Chart regularity also holds on a one-sided time set. -/
private theorem contDiffOn_nativeFlowChart {I : Set ℝ} (F : ℝ × M → E)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (a : OpenPartialHomeomorph M Plane) (ha : ContMDiffOn IP IP ∞ a.symm a.target)
    (p : Plane → M) (hp : EqOn p a.symm a.target) :
    ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p z.2)) (I ×ˢ a.target) := by
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × Plane) IP ∞ (a.symm ∘ Prod.snd) (I ×ˢ a.target) :=
    ha.comp contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  have hIn : ContMDiffOn 𝓘(ℝ, ℝ × Plane) ((IR).prod IP) ∞
      (fun z ↦ (z.1,a.symm z.2)) (I ×ˢ a.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hP
  have h := hF.comp hIn (fun _ hz ↦ ⟨hz.1,mem_univ _⟩)
  exact (h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffOn.congr
    (fun z hz ↦ congrArg (fun x ↦ F (z.1,x)) (hp hz.2))

set_option maxHeartbeats 600000 in
private theorem exists_nativeFlowCharts_on
    [IsManifold IP ∞ M] [SecondCountableTopology M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
    (F : ℝ × M → E) (I : Set ℝ) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {K : Set ℝ} (hWin : K ⊆ I)
    (hFlow : ∀ s ∈ K, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s) :
    (∀ s ∈ I, ContMDiff IP 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x))) ∧
    ∃ (center : ℕ → M) (p : ℕ → Plane → M),
      let a := fun i ↦ chartAt Plane (center i)
      (⋃ j, (a j).source) = univ ∧
      (∀ j, ContMDiffOn IP IP ∞ (a j).symm (a j).target) ∧
      (∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source) ∧
      (∀ j, Measurable (p j)) ∧
      (∀ j, EqOn (p j) (a j).symm (a j).target) ∧
      (∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target)) ∧
      (∀ l z, z ∈ I ×ˢ (a l).target →
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i))) ∧
      (∀ l z, z ∈ K ×ˢ (a l).target →
        fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2) := by
  obtain ⟨center,p,hCover,hChart,hp,hInv,ha⟩ := exists_countable_nativeMaterialCharts M
  let a := fun i ↦ chartAt Plane (center i)
  let f (l : ℕ) (z : ℝ × Plane) := F (z.1,p l z.2)
  have hSpace := contMDiff_nativeFlowSlice hF
  have hSlice (s : ℝ) (hs : s ∈ I) : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ F (s,x)) :=
    (hSpace s hs).of_le (by simp)
  have hLocal (l : ℕ) : ContDiffOn ℝ 2 (f l) (I ×ˢ (a l).target) :=
    contDiffOn_nativeFlowChart F hF (a l) (hChart l) (p l) (hInv l)
  have hAt (l : ℕ) (s : ℝ) (hs : s ∈ I) (w : Plane) (hw : w ∈ (a l).target) :
      DifferentiableAt ℝ (f l) (s,w) :=
    ((hLocal l).differentiableOn (by decide)).differentiableAt
      ((hI.prod (a l).open_target).mem_nhds ⟨hs,hw⟩)
  refine ⟨hSpace,center,p,eq_univ_of_forall (fun x ↦ mem_iUnion.mpr (hCover x)),
    hChart,ha,hp,hInv,hLocal,?_,?_⟩
  · rintro l ⟨s,w⟩ ⟨hs,hw⟩
    let X := fun x ↦ F (s,x)
    have he : X ∘ p l =ᶠ[𝓝 w] X ∘ (a l).symm :=
      ((a l).open_target.eventually_mem hw).mono fun _ hz ↦ congrArg X (hInv l hz)
    have hRank : Injective (fderiv ℝ (X ∘ p l) w) := by
      rw [he.fderiv_eq]
      exact injective_fderiv_comp_nativeChartInverse X (hSlice s hs) (hImm s hs) (center l) hw
    have hD (e : Plane) : fderiv ℝ (X ∘ p l) w e = fderiv ℝ (f l) (s,w) (0,e) :=
      DFunLike.congr_fun ((hAt l s hs w hw).hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)).fderiv e
    have hBasis : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
      funext i
      fin_cases i <;> simp
    change LinearIndependent ℝ (fun i ↦ fderiv ℝ (f l) (s,w) (0,frame i))
    simp only [← hD,hBasis]
    exact (Module.Basis.finTwoProd ℝ).linearIndependent.map'
      (fderiv ℝ (X ∘ p l) w).toLinearMap (LinearMap.ker_eq_bot.mpr hRank)
  · rintro l ⟨s,w⟩ ⟨hs,hw⟩
    let x := p l w
    let X := fun q ↦ F (s,q)
    let c := chartAt Plane x
    have hLine : HasDerivAt (fun u : ℝ ↦ (u,w)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
    have hD : HasDerivAt (f l ∘ fun u ↦ (u,w)) (fderiv ℝ (f l) (s,w) (1,0)) s :=
      (hAt l s (hWin hs) w hw).hasFDerivAt.comp_hasDerivAt s hLine
    have hX : x ∈ (a l).source ∧ a l x = w := by
      dsimp only [x]
      rw [hInv l hw]
      exact ⟨(a l).map_target hw,(a l).right_inv hw⟩
    have hc : c x ∈ c.target := c.map_source (mem_chart_source Plane x)
    have hC := ((contDiffOn_comp_nativeChartInverse X (hSlice s (hWin hs)) x).contDiffAt
      (c.open_target.mem_nhds hc)).of_le (by decide : (2 : ℕ∞ω) ≤ 3)
    have hRank := injective_fderiv_comp_nativeChartInverse X (hSlice s (hWin hs))
      (hImm s (hWin hs)) x hc
    have hH := chartMeanCurvatureVector_eq_of_material_chart_overlap (a l) c
      (hInv l) (fun _ _ ↦ rfl) (contDiffOn_nativeChartTransition (center l) x)
      (contDiffOn_nativeChartTransition x (center l)) (F := X)
      ⟨hX.1,mem_chart_source Plane x⟩ hC hRank
    rw [hX.2] at hH
    exact (hD.unique (hFlow s hs x)).trans hH.symm

/-- A single countable atlas works for the whole time window. The
spatial frame comes from the injective manifold derivative. The velocity
is the mean curvature in those same coordinates, by chart invariance. -/
public theorem exists_nativeFlowCharts
    [IsManifold IP ∞ M] [SecondCountableTopology M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
    (F : ℝ × M → E) (I : Set ℝ) (hI : IsOpen I)
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (I ×ˢ univ))
    (hImm : ∀ s ∈ I, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    {t : ℝ} (hWin : Icc 0 t ⊆ I)
    (hFlow : ∀ s ∈ Icc 0 t, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s) :
    (∀ s ∈ I, ContMDiff IP 𝓘(ℝ, E) ∞ (fun x ↦ F (s,x))) ∧
    ∃ (center : ℕ → M) (p : ℕ → Plane → M),
      let a := fun i ↦ chartAt Plane (center i)
      (⋃ j, (a j).source) = univ ∧
      (∀ j, ContMDiffOn IP IP ∞ (a j).symm (a j).target) ∧
      (∀ j l, ContDiffOn ℝ 2 ((a j).symm.trans (a l)) ((a j).symm.trans (a l)).source) ∧
      (∀ j, Measurable (p j)) ∧
      (∀ j, EqOn (p j) (a j).symm (a j).target) ∧
      (∀ l, ContDiffOn ℝ 2 (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) (I ×ˢ (a l).target)) ∧
      (∀ l z, z ∈ I ×ˢ (a l).target →
        LinearIndependent ℝ (fun i ↦ fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (0,frame i))) ∧
      (∀ l z, z ∈ Icc 0 t ×ˢ (a l).target →
        fderiv ℝ (fun z : ℝ × Plane ↦ F (z.1,p l z.2)) z (1,0) =
          chartMeanCurvatureVector (fun w ↦ F (z.1,p l w)) frame z.2) :=
  exists_nativeFlowCharts_on F I hI hF hImm hWin hFlow

end LeanGeometry.Ilmanen1995
