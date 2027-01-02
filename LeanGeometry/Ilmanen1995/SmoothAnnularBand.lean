module

public import LeanGeometry.Ilmanen1995.RegularSliceTraversal
public import LeanGeometry.Ilmanen1995.LevelTransport
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # A smooth periodic chart for a regular annular band

Ilmanen (1995), Lemma 12. Transport one compact level throughout the
open interval using the normalized gradient. Rank two follows from
the radius function and the smooth retraction onto the starting level.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J" => Ioc (0 : ℝ) (2 * Real.pi)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold IP ∞ X]
    [T2Space X] [SecondCountableTopology X]
    {f : X → ℝ} {R : ℝ}

omit [IsManifold IP ∞ X] [T2Space X] [SecondCountableTopology X] in
private theorem band_rank_of_retraction {g : Plane → X} {r : X → X} {γ : ℝ → X}
    {p : Plane} (hf : ContMDiff IP IR ∞ f) (hr : ContMDiff IP IP ∞ r)
    (hg : ContMDiffAt IP IP ∞ g p) (hγ : ContMDiff IR IP ∞ γ)
    (hi : Injective (mfderiv IR IP γ p.2))
    (hfst : (f ∘ g) =ᶠ[𝓝 p] Prod.fst) (hsnd : (r ∘ g) =ᶠ[𝓝 p] (γ ∘ Prod.snd)) :
    Injective (mfderiv IP IP g p) := by
  intro v w hvw
  have hg' := hg.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp p (hf.mdifferentiableAt (by simp)) hg'
  rw [mfderiv_eq_fderiv, hfst.fderiv_eq, fderiv_fst] at h₁
  have h₂ := mfderiv_comp p (hr.mdifferentiableAt (by simp)) hg'
  have h₃ := mfderiv_comp p (hγ.mdifferentiableAt (by simp))
    (differentiableAt_snd.mdifferentiableAt (𝕜 := ℝ))
  rw [mfderiv_eq_fderiv, fderiv_snd] at h₃
  have heq := hsnd.symm.mfderiv_eq (I := IP) (I' := IP)
  rw [h₂, h₃] at heq
  apply Prod.ext
  · exact (DFunLike.congr_fun h₁ v).trans
      ((congrArg (mfderiv IP IR f (g p)) hvw).trans (DFunLike.congr_fun h₁ w).symm)
  · apply hi
    refine (DFunLike.congr_fun heq v).trans (Eq.trans ?_ (DFunLike.congr_fun heq w).symm)
    simp only [ContinuousLinearMap.comp_apply, hvw]

/-- A connected smooth surface with regular radius and compact interior
bands admits a rank-two smooth polar parametrization traversing the
material surface exactly once on the half-open angular domain. -/
public theorem exists_smooth_annular_band [ConnectedSpace X] {b₀ : ℝ}
    (hf : ContMDiff IP IR ∞ f)
    (hreg : ∀ x, mfderiv IP IR f x ≠ 0) (hr : ∀ x, f x ∈ Ioo b₀ R)
    (hc : ∀ c d : ℝ, b₀ < c → d < R → IsCompact (f ⁻¹' Icc c d)) :
    ∃ g : Plane → X, ContMDiffOn IP IP ∞ g (Ioo b₀ R ×ˢ univ) ∧
      (∀ p ∈ Ioo b₀ R ×ˢ univ, Injective (mfderiv IP IP g p)) ∧
      (∀ p ∈ Ioo b₀ R ×ˢ univ, f (g p) = p.1) ∧
      (∀ s, Periodic (fun t ↦ g (s,t)) (2 * Real.pi)) ∧
      BijOn g (Ioo b₀ R ×ˢ J) univ := by
  obtain ⟨T, hT, hlev, hid, hcomp⟩ :=
    exists_smooth_level_transport hf
      (fun x ↦ TauCeti.mvfderiv_eq_zero_iff.not.mpr (hreg x)) hr hc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let a := f x₀
  have ha : a ∈ Ioo b₀ R := hr x₀
  let r (x : X) := T (a,x)
  have ho : IsOpen (Ioo b₀ R ×ˢ (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have hsm : ContMDiff IP IP ∞ r := by
    intro x
    exact (hT.contMDiffAt (ho.mem_nhds ⟨ha, mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have heq : {y | f y = a} = range r := by
    ext y
    constructor
    · intro h
      exact ⟨y, by unfold r; rw [← show f y = a from h, hid]⟩
    · rintro ⟨z,rfl⟩
      exact hlev a ha z
  have hconn : ConnectedSpace {y // f y = a} :=
    isConnected_iff_connectedSpace.mp (show IsConnected {y | f y = a} by rw [heq]; exact isConnected_range hsm.continuous)
  have hK : IsCompact {y | f y = a} := by
    simpa [Icc_self, preimage, mem_singleton_iff] using hc a a ha.1 ha.2
  let c : ConnectedComponents {y // f y = a} := ConnectedComponents.mk ⟨x₀, rfl⟩
  obtain ⟨γ,hγ,hper,hi,hbij,hm⟩ :=
    (exists_regular_level_traversal hf hK (fun x _ ↦ hreg x)).2 c
  have hγa (t) : f (γ t) = a := by
    obtain ⟨z,_,hz⟩ := hm t
    rw [← hz]
    exact z.2
  let g : Plane → X := fun p ↦ T (p.1,γ p.2)
  have hg (p) (hp : p ∈ Ioo b₀ R ×ˢ (univ : Set ℝ)) : ContMDiffAt IP IP ∞ g p :=
    (hT.contMDiffAt (ho.mem_nhds ⟨hp.1, mem_univ (γ p.2)⟩)).comp p
      ((contDiff_fst.contMDiff (𝕜 := ℝ) p).prodMk ((hγ.comp contDiff_snd.contMDiff) p))
  have hfg (p) (hp : p ∈ Ioo b₀ R ×ˢ (univ : Set ℝ)) : f (g p) = p.1 :=
    hlev _ hp.1 _
  have hrg (p) (hp : p ∈ Ioo b₀ R ×ˢ (univ : Set ℝ)) : r (g p) = γ p.2 := by
    unfold r g
    rw [hcomp _ ha _ hp.1, ← hγa p.2, hid]
  refine ⟨g, fun p hp ↦ (hg p hp).contMDiffWithinAt, ?_, hfg, ?_, mapsTo_univ _ _, ?_, ?_⟩
  · intro p hp
    have hu := (isOpen_Ioo.prod isOpen_univ).eventually_mem hp
    exact band_rank_of_retraction hf hsm (hg p hp) hγ (hi p.2)
      (hu.mono hfg) (hu.mono hrg)
  · intro s t
    exact congrArg (fun x ↦ T (s,x)) (hper t)
  · intro p hp q hq he
    exact Prod.ext ((hfg p ⟨hp.1,trivial⟩).symm.trans
      ((congrArg f he).trans (hfg q ⟨hq.1,trivial⟩)))
      (hbij.injOn hp.2 hq.2 ((hrg p ⟨hp.1,trivial⟩).symm.trans
        ((congrArg r he).trans (hrg q ⟨hq.1,trivial⟩))))
  · intro x _
    have hx : r x ∈ levelComponent c := by
      refine ⟨⟨r x,hlev a ha x⟩,?_,rfl⟩
      exact Subsingleton.elim _ _
    obtain ⟨t,ht,ht'⟩ := hbij.surjOn hx
    refine ⟨(f x,t), ⟨hr x,ht⟩, ?_⟩
    change T (f x,γ t) = x
    rw [ht', show r x = T (a,x) from rfl, hcomp _ (hr x) _ ha, hid]

end LeanGeometry.Ilmanen1995
