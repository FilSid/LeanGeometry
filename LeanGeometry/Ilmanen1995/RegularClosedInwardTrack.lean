module

public import LeanGeometry.Ilmanen1995.PhysicalBoundaryGraph
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.DimOne

/-! # Regular closed material edges under a smooth inward displacement -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Metric Set Topology
open scoped ComplexConjugate Topology

local notation "I" => unitInterval
local notation "J₀" => Icc (0 : ℝ) 1

variable {B : Type*} [TopologicalSpace B]

/-- Read a field along one labelled closed edge. Only values on the
closed interval enter its derivatives. The clamp supplies a total
function without requiring an identification with a neighboring edge. -/
@[expose] public noncomputable def closedEdgeInwardDirection (b : I → B) (v : B → ℂ) (t : ℝ) : ℂ :=
  v (b (projIcc 0 1 zero_le_one t))

/-- The common-coordinate inward displacement of the labelled closed
edge, with complex notation for its two real coordinates. -/
@[expose] public noncomputable def closedEdgeInwardTrack (γ : ℝ → ℂ) (b : I → B) (v : B → ℂ)
    (z : ℝ × ℝ) : ℂ :=
  γ z.1 + z.2 • closedEdgeInwardDirection b v z.1

/-- A field that factors locally through a smooth material readout
has a smooth one-sided extension along each closed edge. The proof
uses the actual labelled lift even if another visit projects to the
same material point. -/
public theorem exists_closedEdgeInwardDirection_extension
    (p : B → ℂ) (b : I → B) (hb : Continuous b)
    (γ : ℝ → ℂ) {D : Set ℝ} (hD : IsOpen D) (hID : J₀ ⊆ D)
    (hγ : ContDiffOn ℝ 2 γ D) (hRead : ∀ t : I, γ t.val = p (b t))
    (v : B → ℂ)
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p)
    {x : ℝ} (hx : x ∈ J₀) :
    ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧
      closedEdgeInwardDirection b v =ᶠ[𝓝[J₀] x] g ∘ γ ∧
      ContDiffAt ℝ 2 (g ∘ γ) x := by
  let u : I := ⟨x,hx⟩
  obtain ⟨g,hg,he⟩ := hLocal (b u)
  have hproj : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hCenter : (b ∘ projIcc 0 1 zero_le_one) x = b u := by
    rw [Function.comp_apply,projIcc_of_mem _ hx]
  have hLift : Tendsto (b ∘ projIcc 0 1 zero_le_one) (𝓝[J₀] x) (𝓝 (b u)) := by
    rw [← hCenter]
    exact (hb.comp hproj).continuousAt.continuousWithinAt
  have hEq : closedEdgeInwardDirection b v =ᶠ[𝓝[J₀] x] g ∘ γ := by
    filter_upwards [hLift.eventually he, self_mem_nhdsWithin] with t ht htI
    change v (b (projIcc 0 1 zero_le_one t)) = g (γ t)
    rw [projIcc_of_mem _ htI]
    exact (by simpa only [Function.comp_apply,projIcc_of_mem _ htI] using ht :
      v (b ⟨t,htI⟩) = g (p (b ⟨t,htI⟩))).trans (congrArg g (hRead ⟨t,htI⟩).symm)
  exact ⟨g,hg,hEq,hg.contDiffAt.comp x ((hγ x (hID hx)).contDiffAt (hD.mem_nhds (hID hx)))⟩

/-- The two-variable forward chart has a C² extension at every edge
point, including both endpoints of the closed parameter interval.
Its restriction is the actual forward readout in the stored parameter. -/
public theorem exists_closedEdgeInwardTrack_extension
    (p : B → ℂ) (b : I → B) (hb : Continuous b)
    (γ : ℝ → ℂ) {D : Set ℝ} (hD : IsOpen D) (hID : J₀ ⊆ D)
    (hγ : ContDiffOn ℝ 2 γ D) (hRead : ∀ t : I, γ t.val = p (b t))
    (v : B → ℂ)
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p)
    {x : ℝ} (hx : x ∈ J₀) (s : ℝ) :
    ∃ (O : Set ℝ) (P : ℝ × ℝ → ℂ), IsOpen O ∧ x ∈ O ∧
      ContDiffOn ℝ 2 P (O ×ˢ (univ : Set ℝ)) ∧
      ContDiffAt ℝ 2 P (x,s) ∧
      EqOn P (closedEdgeInwardTrack γ b v) ((O ∩ J₀) ×ˢ (univ : Set ℝ)) := by
  obtain ⟨g,hg,he,_⟩ := exists_closedEdgeInwardDirection_extension p b hb γ hD hID hγ hRead v hLocal hx
  obtain ⟨O,hEq,hO,hxO⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let S := O ∩ D
  let P (z : ℝ × ℝ) := γ z.1 + z.2 • g (γ z.1)
  have hS := hO.inter hD
  have hxS : x ∈ S := ⟨hxO,hID hx⟩
  have hBase : ContDiffOn ℝ 2 (γ ∘ Prod.fst) (S ×ˢ (univ : Set ℝ)) :=
    hγ.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1.2)
  have hP : ContDiffOn ℝ 2 P (S ×ˢ (univ : Set ℝ)) :=
    hBase.add (contDiff_snd.contDiffOn.smul (hg.contDiffOn.comp hBase (mapsTo_univ _ _)))
  refine ⟨S,P,hS,hxS,hP,(hP _ ⟨hxS,mem_univ _⟩).contDiffAt
    ((hS.prod isOpen_univ).mem_nhds ⟨hxS,mem_univ _⟩),?_⟩
  intro z hz
  have heq := hEq hz.1.1.1 hz.1.2
  change closedEdgeInwardDirection b v z.1 = g (γ z.1) at heq
  rw [closedEdgeInwardTrack,heq]

private theorem closedEdgeInwardDirection_contDiffOn
    (p : B → ℂ) (b : I → B) (hb : Continuous b)
    (γ : ℝ → ℂ) {D : Set ℝ} (hD : IsOpen D) (hID : J₀ ⊆ D)
    (hγ : ContDiffOn ℝ 2 γ D) (hRead : ∀ t : I, γ t.val = p (b t))
    (v : B → ℂ)
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p) :
    ContDiffOn ℝ 2 (closedEdgeInwardDirection b v) J₀ := by
  intro t ht
  obtain ⟨g,_,he,hCg⟩ :=
    exists_closedEdgeInwardDirection_extension p b hb γ hD hID hγ hRead v hLocal ht
  exact hCg.contDiffWithinAt.congr_of_eventuallyEq_of_mem he ht

omit [TopologicalSpace B] in
/-- On a closed edge the time-depth tangent is the true field value,
and the edge tangent is the sum of the original and field derivatives.
The calculation uses the within derivative at the two endpoints. -/
public theorem derivWithin_closedEdgeInwardTrack
    (γ : ℝ → ℂ) (b : I → B) (v : B → ℂ)
    (hγ : ContDiffOn ℝ 2 γ J₀) (hv : ContDiffOn ℝ 2 (closedEdgeInwardDirection b v) J₀)
    {x : ℝ} (hx : x ∈ J₀) (s : ℝ) :
    derivWithin (fun t ↦ closedEdgeInwardTrack γ b v (t,s)) J₀ x =
      derivWithin γ J₀ x + s • derivWithin (closedEdgeInwardDirection b v) J₀ x := by
  have hA := ((hγ.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hB := ((hv.differentiableOn (by norm_num)) x hx).hasDerivWithinAt.const_smul s
  exact (hA.add hB).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

/-- Finite many actual oriented edge tracks stay regular for one
common positive depth. The determinant uses the same inward direction
chosen on the entire labelled closed edge. -/
public theorem exists_uniform_regular_closedEdgeInwardTracks
    {J : Type*} [Finite J]
    (p : B → ℂ) (b : J → I → B) (hb : ∀ j, Continuous (b j))
    (γ : J → ℝ → ℂ) (D : J → Set ℝ) (hD : ∀ j, IsOpen (D j))
    (hID : ∀ j, J₀ ⊆ D j) (hγ : ∀ j, ContDiffOn ℝ 2 (γ j) (D j))
    (hRead : ∀ j (t : I), γ j t.val = p (b j t))
    (v : B → ℂ)
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p)
    (hDet : ∀ j, ∀ x ∈ J₀,
      0 < (conj (derivWithin (γ j) J₀ x) * closedEdgeInwardDirection (b j) v x).im) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (-δ) δ, ∀ j,
      let P (t : ℝ) := closedEdgeInwardTrack (γ j) (b j) v (t,s)
      ContDiffOn ℝ 2 P J₀ ∧ ∀ x ∈ J₀,
        derivWithin P J₀ x ≠ 0 ∧
          0 < (conj (derivWithin P J₀ x) * closedEdgeInwardDirection (b j) v x).im := by
  let d j := closedEdgeInwardDirection (b j) v
  have hγS j : ContDiffOn ℝ 2 (γ j) J₀ := (hγ j).mono (hID j)
  have hDS j : ContDiffOn ℝ 2 (d j) J₀ :=
    closedEdgeInwardDirection_contDiffOn p (b j) (hb j) (γ j) (hD j) (hID j) (hγ j) (hRead j) v hLocal
  let a (j : J) (t : ℝ) := (conj (derivWithin (γ j) J₀ t) * d j t).im
  let c (j : J) (t : ℝ) := (conj (derivWithin (d j) J₀ t) * d j t).im
  have hA j : ContinuousOn (a j) J₀ :=
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn ((hγS j).continuousOn_derivWithin
        uniqueDiffOn_Icc_zero_one (by norm_num))).mul (hDS j).continuousOn)
  have hC j : ContinuousOn (c j) J₀ :=
    Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn ((hDS j).continuousOn_derivWithin
        uniqueDiffOn_Icc_zero_one (by norm_num))).mul (hDS j).continuousOn)
  have hEach (j : J) : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ J₀, 0 < a j x + s * c j x := by
    have hN : (J₀).Nonempty := ⟨0,le_rfl,zero_le_one⟩
    obtain ⟨u,hu,huMin⟩ := isCompact_Icc.exists_isMinOn hN (hA j)
    obtain ⟨w,hw,hwMax⟩ := isCompact_Icc.exists_isMaxOn hN ((hC j).abs)
    have hU : 0 < a j u := hDet j u hu
    have hW : 0 ≤ |c j w| := abs_nonneg _
    let ε := a j u / (|c j w| + 1)
    have hε : 0 < ε := div_pos hU (by positivity)
    have hNear : ∀ᶠ s : ℝ in 𝓝 0, |s| < ε := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℝ)) hε)] with s hs
      simpa only [mem_ball,Real.dist_eq,sub_zero] using hs
    filter_upwards [hNear] with s hs x hx
    have hm : a j u ≤ a j x := huMin hx
    have hM : |c j x| ≤ |c j w| := hwMax hx
    have hProd : |s * c j x| < a j u := by
      rw [abs_mul]
      have hθ : |s| * (|c j w| + 1) < a j u := (lt_div_iff₀ (by positivity)).mp hs
      exact (mul_le_mul_of_nonneg_left (hM.trans (by linarith)) (abs_nonneg s)).trans_lt hθ
    linarith [(abs_lt.mp hProd).1]
  have hAll : ∀ᶠ s : ℝ in 𝓝 0, ∀ j x, x ∈ J₀ → 0 < a j x + s * c j x :=
    eventually_all.mpr hEach
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨δ,hδ,fun s hs j ↦ ⟨?_,?_⟩⟩
  · change ContDiffOn ℝ 2 (fun t ↦ γ j t + s • d j t) J₀
    exact (hγS j).add ((contDiffOn_const (c := s)).smul (hDS j))
  · intro x hx
    have hs' : s ∈ ball (0 : ℝ) δ := by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using hs
    have hPos := hNear hs' j x hx
    have hDet' :
        0 < (conj (derivWithin (fun t ↦ closedEdgeInwardTrack (γ j) (b j) v (t,s)) J₀ x) * d j x).im := by
      rw [derivWithin_closedEdgeInwardTrack (γ j) (b j) v (hγS j) (hDS j) hx s]
      have he :
          (conj (derivWithin (γ j) J₀ x + s • derivWithin (d j) J₀ x) * d j x).im =
            a j x + s * c j x := by
        rw [map_add,Complex.real_smul,map_mul,Complex.conj_ofReal,add_mul,Complex.add_im,mul_assoc]
        simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,a,c]
      rw [he]
      exact hPos
    exact ⟨fun he ↦ by simp [he] at hDet',hDet'⟩

end LeanGeometry.Ilmanen1995
