module

public import LeanGeometry.Ilmanen1995.PhysicalGraphEdgeTransversality
public import LeanGeometry.Ilmanen1995.ClosedInwardTrackJacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Uniform actual collars along regular closed edges -/

namespace LeanGeometry.Ilmanen1995

open Function Filter Metric Set Topology
open scoped ComplexConjugate Topology

local notation "I" => unitInterval
local notation "J₀" => Icc (0 : ℝ) 1

private theorem exists_uniform_regular_closedEdgeInwardTracks_of_det_ne_zero
    {B J : Type*} [TopologicalSpace B] [Finite J]
    (p : B → ℂ) (b : J → I → B) (hb : ∀ j, Continuous (b j))
    (γ : J → ℝ → ℂ) (D : J → Set ℝ) (hD : ∀ j, IsOpen (D j))
    (hID : ∀ j, J₀ ⊆ D j) (hγ : ∀ j, ContDiffOn ℝ 2 (γ j) (D j))
    (hRead : ∀ j (t : I), γ j t.val = p (b j t))
    (v : B → ℂ)
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p)
    (hZero : ∀ (j : J) (t : I), (conj (derivWithin (γ j) J₀ t.val) *
      closedEdgeInwardDirection (b j) v t.val).im ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (-δ) δ, ∀ j,
      let track (t : ℝ) := closedEdgeInwardTrack (γ j) (b j) v (t,s)
      ContDiffOn ℝ 2 track J₀ ∧ ∀ t ∈ J₀,
        derivWithin track J₀ t ≠ 0 ∧
          ∃ (O : Set ℝ) (P : ℝ × ℝ → ℂ), IsOpen O ∧ t ∈ O ∧
            ContDiffOn ℝ 2 P (O ×ˢ (univ : Set ℝ)) ∧
            ContDiffAt ℝ 2 P (t,s) ∧
            Bijective (fderiv ℝ P (t,s)) ∧
            EqOn P (closedEdgeInwardTrack (γ j) (b j) v) ((O ∩ J₀) ×ˢ (univ : Set ℝ)) := by
  let d j := closedEdgeInwardDirection (b j) v
  have hγS j : ContDiffOn ℝ 2 (γ j) J₀ := (hγ j).mono (hID j)
  have hDS j : ContDiffOn ℝ 2 (d j) J₀ := by
    intro t ht
    obtain ⟨g,_,he,hCg⟩ :=
      exists_closedEdgeInwardDirection_extension p (b j) (hb j) (γ j) (hD j) (hID j) (hγ j) (hRead j) v hLocal ht
    exact hCg.contDiffWithinAt.congr_of_eventuallyEq_of_mem he ht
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
  have hEach (j : J) : ∀ᶠ s : ℝ in 𝓝 0, ∀ t : I, a j t.val + s * c j t.val ≠ 0 := by
    let P (z : ℝ × I) := a j z.2.val + z.1 * c j z.2.val
    have hP : Continuous P := ((hA j).domRestrict.comp continuous_snd).add
      (continuous_fst.mul ((hC j).domRestrict.comp continuous_snd))
    have hU : IsOpen {z | P z ≠ 0} := isOpen_ne_fun hP continuous_const
    have hNear : ∀ t ∈ (univ : Set I), ∀ᶠ z : ℝ × I in 𝓝 (0,t), P z ≠ 0 := by
      intro t _
      exact hU.mem_nhds (show P (0,t) ≠ 0 by simpa only [P,zero_mul,add_zero] using hZero j t)
    simpa only [mem_univ, true_implies] using isCompact_univ.eventually_forall_of_forall_eventually hNear
  have hAll : ∀ᶠ s : ℝ in 𝓝 0, ∀ j (t : I), a j t.val + s * c j t.val ≠ 0 :=
    eventually_all.mpr hEach
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨δ,hδ,fun s hs j ↦ ⟨?_,?_⟩⟩
  · change ContDiffOn ℝ 2 (fun t ↦ γ j t + s • d j t) J₀
    exact (hγS j).add ((contDiffOn_const (c := s)).smul (hDS j))
  · intro x hx
    have hs' : s ∈ ball (0 : ℝ) δ := by
      simpa only [mem_ball,Real.dist_eq,sub_zero,abs_lt,mem_Ioo] using hs
    have hNe := hNear hs' j ⟨x,hx⟩
    have hDet :
        (conj (derivWithin (fun t ↦ closedEdgeInwardTrack (γ j) (b j) v (t,s)) J₀ x) * d j x).im ≠ 0 := by
      rw [derivWithin_closedEdgeInwardTrack (γ j) (b j) v (hγS j) (hDS j) hx s]
      have he :
          (conj (derivWithin (γ j) J₀ x + s • derivWithin (d j) J₀ x) * d j x).im =
            a j x + s * c j x := by
        rw [map_add,Complex.real_smul,map_mul,Complex.conj_ofReal,add_mul,Complex.add_im,mul_assoc]
        simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,a,c]
      rw [he]
      exact hNe
    have hReg : derivWithin (fun t ↦ closedEdgeInwardTrack (γ j) (b j) v (t,s)) J₀ x ≠ 0 :=
      fun he ↦ by simp [he] at hDet
    obtain ⟨O,P,hO,hxO,hPS,hP,hEq⟩ := exists_closedEdgeInwardTrack_extension p (b j) (hb j)
      (γ j) (hD j) (hID j) (hγ j) (hRead j) v hLocal hx s
    exact ⟨hReg,O,P,hO,hxO,hPS,hP,
      bijective_fderiv_closedEdgeInwardTrack_extension (b j) (γ j) v hx hO hxO P
        (hP.differentiableAt (by norm_num)) hEq hDet,hEq⟩

/-- The inward field and its smooth readout may be defined only on
the distinguished boundary visits. Graphs live in the full cut-open
space, while the differentiated field remains on its boundary domain. -/
public theorem exists_uniform_regular_closedEdgeInwardTracks_on_visits
    {X B J : Type*} [TopologicalSpace X] [TopologicalSpace B] [Finite J]
    (p : X → ℂ) (V : Set X) (i : B → X) (hi : Continuous i)
    (b : J → I → B) (hb : ∀ j, Continuous (b j))
    (hbV : ∀ j t, i (b j t) ∉ V)
    (hGraph : ∀ q ∉ V, Nonempty (PhysicalBoundaryGraph p V q))
    (γ : J → ℝ → ℂ) (D : J → Set ℝ) (hD : ∀ j, IsOpen (D j))
    (hID : ∀ j, J₀ ⊆ D j) (hγ : ∀ j, ContDiffOn ℝ 2 (γ j) (D j))
    (hRead : ∀ j (t : I), γ j t.val = p (i (b j t)))
    (hRegular : ∀ j, ∀ t ∈ J₀, derivWithin (γ j) J₀ t ≠ 0)
    (v : B → ℂ) (hv : ∀ q : B, i q ∉ V → IsStrictMaterialInward p V (i q) (v q))
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ (p ∘ i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (-δ) δ, ∀ j,
      let track (t : ℝ) := closedEdgeInwardTrack (γ j) (b j) v (t,s)
      ContDiffOn ℝ 2 track J₀ ∧ ∀ t ∈ J₀,
        derivWithin track J₀ t ≠ 0 ∧
          ∃ (O : Set ℝ) (P : ℝ × ℝ → ℂ), IsOpen O ∧ t ∈ O ∧
            ContDiffOn ℝ 2 P (O ×ˢ (univ : Set ℝ)) ∧
            ContDiffAt ℝ 2 P (t,s) ∧
            Bijective (fderiv ℝ P (t,s)) ∧
            EqOn P (closedEdgeInwardTrack (γ j) (b j) v) ((O ∩ J₀) ×ˢ (univ : Set ℝ)) := by
  apply exists_uniform_regular_closedEdgeInwardTracks_of_det_ne_zero
    (p ∘ i) b hb γ D hD hID hγ hRead v hLocal
  intro j t
  obtain ⟨G⟩ := hGraph (i (b j t)) (hbV j t)
  have h := G.closedEdge_inwardDet_ne_zero_of_strictMaterialInward
    (i ∘ b j) (hi.comp (hb j)) (hbV j) (γ j) (hRead j) t.property rfl
    ((hγ j).differentiableOn (by norm_num) _ (hID j t.property) |>.mono (hID j)) (hRegular j _ t.property)
    (hv (b j t) (hbV j t))
  change (conj (derivWithin (γ j) J₀ t.val) * v (b j (projIcc 0 1 zero_le_one t.val))).im ≠ 0
  rwa [projIcc_of_mem _ t.property]

/-- A single strict inward field yields the same positive thickness for
all finitely many regular lifted closed edges. Every edge extension
at that thickness has an invertible two-dimensional derivative.
The edge derivatives at the endpoints are one-sided and refer to the
original labelled visit. -/
public theorem exists_uniform_regular_closedEdgeInwardTracks_of_strictMaterialInward
    {B J : Type*} [TopologicalSpace B] [Finite J]
    (p : B → ℂ) (V : Set B) (b : J → I → B) (hb : ∀ j, Continuous (b j))
    (hbV : ∀ j t, b j t ∉ V)
    (hGraph : ∀ q ∉ V, Nonempty (PhysicalBoundaryGraph p V q))
    (γ : J → ℝ → ℂ) (D : J → Set ℝ) (hD : ∀ j, IsOpen (D j))
    (hID : ∀ j, J₀ ⊆ D j) (hγ : ∀ j, ContDiffOn ℝ 2 (γ j) (D j))
    (hRead : ∀ j (t : I), γ j t.val = p (b j t))
    (hRegular : ∀ j, ∀ t ∈ J₀, derivWithin (γ j) J₀ t ≠ 0)
    (v : B → ℂ) (hv : ∀ q ∉ V, IsStrictMaterialInward p V q (v q))
    (hLocal : ∀ q : B, ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧ v =ᶠ[𝓝 q] g ∘ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (-δ) δ, ∀ j,
      let track (t : ℝ) := closedEdgeInwardTrack (γ j) (b j) v (t,s)
      ContDiffOn ℝ 2 track J₀ ∧ ∀ t ∈ J₀,
        derivWithin track J₀ t ≠ 0 ∧
          ∃ (O : Set ℝ) (P : ℝ × ℝ → ℂ), IsOpen O ∧ t ∈ O ∧
            ContDiffOn ℝ 2 P (O ×ˢ (univ : Set ℝ)) ∧
            ContDiffAt ℝ 2 P (t,s) ∧
            Bijective (fderiv ℝ P (t,s)) ∧
            EqOn P (closedEdgeInwardTrack (γ j) (b j) v) ((O ∩ J₀) ×ˢ (univ : Set ℝ)) := by
  exact exists_uniform_regular_closedEdgeInwardTracks_on_visits p V id continuous_id
    b hb hbV hGraph γ D hD hID hγ hRead hRegular v hv hLocal

end LeanGeometry.Ilmanen1995
