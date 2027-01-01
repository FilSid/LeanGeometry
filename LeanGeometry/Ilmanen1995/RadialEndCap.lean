module

public import TauCeti.Topology.PunctureFilling
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.LeftRightNhds

/-! # A common radial cap for the ends over one concentration point

In the final excision on p. 25 of Ilmanen (1995), Theorem 1(iii), all the sheets over
a sufficiently small ball at a concentration point must be accounted for. Properness
of the filled map gives coverage. Hausdorff separation and the exact radial formula
give uniqueness among the ends over that point.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Metric Set Topology TauCeti TauCeti.PunctureFilling

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {Y ι E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    {φ : ι → 𝔻* → Y} {f : Y → E} {c : ι → E} {R : ι → ℝ} {Q : Set E}

/-- On a small ball at `q`, the original surface is covered by the punctured charts
over `q` without overlap. The radius is strictly smaller than every chart radius
over that point. The hypotheses are the topological and radial conclusions of
`unconditional_theorem1_punctureFilling`. -/
public theorem exists_radialEndCap
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (hR : ∀ i, 0 < R i)
    (hrad : ∀ i (z : 𝔻*), ‖f (φ i z) - c i‖ = R i * ‖(z : ℂ)‖)
    (hfin : ∀ q ∈ Q, {i | c i = q}.Finite)
    (hT2 : T2Space (PunctureFilling φ))
    (hcont : Continuous (PunctureFilling.extend (φ := φ) f c))
    (hQ : PunctureFilling.extend (φ := φ) f c ⁻¹' Q = range (center φ))
    (hcompact : ∀ K : Set E, IsCompact K →
      IsCompact (PunctureFilling.extend (φ := φ) f c ⁻¹' K))
    (q : E) (hq : q ∈ Q) :
    ∃ δ > 0, (∀ i, c i = q → δ < R i) ∧
      ∀ y, f y ∈ ball q δ → ∃! i, c i = q ∧ y ∈ range (φ i) := by
  let g := PunctureFilling.extend (φ := φ) f c
  have hp : IsProperMap g :=
    isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK ↦ hcompact K hK⟩
  have hc (i : ι) := (hφ i).continuous
  -- Every point of the fiber is a center, with an open filled disc around it.
  have hcover : ∀ᶠ w in 𝓝 q, ∀ x ∈ g ⁻¹' {w}, ∃ i, c i = q ∧ x ∈ range (disc φ i) := by
    apply hp.isClosedMap.eventually_nhds_fiber
    intro x hx
    change g x = q at hx
    have hx' : x ∈ range (center φ) := by
      rw [← hQ]
      exact show g x ∈ Q from hx.symm ▸ hq
    obtain ⟨i,rfl⟩ := hx'
    filter_upwards [(isOpenEmbedding_disc hc (hφ i)).isOpen_range.mem_nhds
      (show center φ i ∈ range (disc φ i) from ⟨0,disc_zero i⟩)] with z hz
    exact ⟨i,(extend_center f c i).symm.trans hx,hz⟩
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp hcover
  -- Separate the filled centers by subdiscs and use one ambient radius for all of them.
  have hd : {i | c i = q}.PairwiseDisjoint (fun i ↦ 𝓝 (center φ i)) :=
    fun _ _ _ _ hne ↦ disjoint_nhds_nhds.mpr (center_injective.ne hne)
  obtain ⟨ρ,hρ,hsep⟩ := hd.exists_mem_filter_basis (hfin q hq)
    (fun i ↦ hasBasis_nhds_center hc (hφ i).isOpenMap)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ {i | c i = q}, δ < R i ∧ δ < R i * ρ i := by
    refine (eventually_all_finite (hfin q hq)).mpr fun i _ ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT (hR i), Ioo_mem_nhdsGT (mul_pos (hR i) (hρ i))]
      with δ h₁ h₂ using ⟨h₁.2,h₂.2⟩
  obtain ⟨δ,hδ,hδ'⟩ := (hsmall.and (Ioo_mem_nhdsGT hs)).exists
  refine ⟨δ,hδ'.1,fun i hi ↦ (hδ i hi).1,?_⟩
  intro y hy
  obtain ⟨i,hi,z,hz⟩ := hball (ball_subset_ball hδ'.2.le hy) (incl φ y)
    (extend_incl f c y)
  obtain ⟨w,_,hw⟩ := disc_eq_incl_iff.mp hz
  have hmem (j : ι) (hj : c j = q) (hyj : y ∈ range (φ j)) :
      incl φ y ∈ disc φ j '' {u | ‖(u : ℂ)‖ < ρ j} := by
    obtain ⟨v,hv⟩ := hyj
    refine ⟨inclusion sdiff_subset v, ?_, (disc_inclusion j v).trans (congrArg (incl φ) hv)⟩
    change ‖(v : ℂ)‖ < ρ j
    apply lt_of_mul_lt_mul_left _ (hR j).le
    rw [← hrad, hv, hj, ← dist_eq_norm]
    exact (mem_ball.mp hy).trans (hδ j hj).2
  refine ⟨i,⟨hi,w,hw⟩,?_⟩
  rintro j ⟨hj,hyj⟩
  by_contra hne
  exact disjoint_left.mp (hsep hj hi hne) (hmem j hj hyj) (hmem i hi ⟨w,hw⟩)

end LeanGeometry.Ilmanen1995
