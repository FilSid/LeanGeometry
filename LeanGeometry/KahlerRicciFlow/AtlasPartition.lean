module

public import LeanGeometry.Geometry.Kahler.GlobalPotential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth localization for the finite cover in the KAWA heat problem

The weights depend only on space. Their closed supports lie over the interiors of the
coordinate sets, so products with smooth space-time functions extend across chart boundaries.
-/

public section
namespace KAWA
open Set Filter IsManifold
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

local notation "V" => (Fin n → ℂ)

/-- A smooth partition of unity indexed by the original finite cover, with each closed
support contained in the corresponding chart over the interior of the coordinate set. -/
theorem exists_chart_partition [T2Space X] [CompactSpace X] {s : Finset X} {e : X → Chart n X}
    {K : X → Set V}
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i)) :
    ∃ ρ : ↥s → X → ℝ, (∀ i, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i x, 0 ≤ ρ i x) ∧ (∀ x, ∑ i, ρ i x = 1) ∧
      ∀ i x, x ∈ tsupport (ρ i) → x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  let U : ↥s → Set X := fun i ↦ (e i).val.source ∩ (e i).val ⁻¹' interior (K i)
  have ho : ∀ i, IsOpen (U i) := fun i ↦ (e i).val.isOpen_inter_preimage isOpen_interior
  have hU : univ ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i, hi, hx, hk⟩ := hc x
    exact mem_iUnion_of_mem (⟨i, hi⟩ : ↥s) ⟨hx, hk⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) isClosed_univ U ho hU
  refine ⟨fun i ↦ f i, fun i ↦ (f i).contMDiff, f.nonneg, fun x ↦ ?_, fun i _ hx ↦ hf i hx⟩
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ x)

/-- Weighting a smooth function of coordinates and time by a smooth function supported
inside the chart gives a globally smooth space-time function. -/
theorem contMDiff_chart_weighted (e : Chart n X) {ρ : X → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ρ)
    (hs : ∀ x, x ∈ tsupport ρ → x ∈ e.val.source)
    {q : V × ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℝ ↦ ρ p.1 * q (e.val p.1, p.2)) := by
  let : IsManifold 𝓘(ℝ, V) ∞ X := real_smooth_manifold
  intro p
  by_cases hp : p.1 ∈ tsupport ρ
  · have he := subset_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) e.property
    have hd := contMDiffAt_of_mem_maximalAtlas he (hs _ hp)
    have hfst : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ∞ Prod.fst p := contMDiffAt_fst
    have hg := (hd.comp p hfst).prodMk_space contMDiffAt_snd
    exact ((hρ _).comp p hfst).mul ((contMDiffAt_iff_contDiffAt.mpr hq.contDiffAt).comp p hg)
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
      (continuous_fst.tendsto p)] with y hy
    change ρ y.1 = 0 at hy
    exact (congrArg (· * q (e.val y.1, y.2)) hy).trans (zero_mul _)

end KAWA
