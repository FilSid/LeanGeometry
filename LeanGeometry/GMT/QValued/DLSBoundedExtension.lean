module

public import LeanGeometry.GMT.QValued.DLSLineExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
import LeanGeometry.GMT.QValued.DLSGlobalRetraction
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-! # Lipschitz extensions preserving all collapsed-ball bounds

De Lellis–Spadaro, arXiv:0803.0060v4, Theorem 1.7, p. 12, (1.8).
For any nonempty data set, intersect all closed balls centered at collapsed
configurations which contain the data. Its inverse image in the ordered Hilbert
space is closed and convex. Nearest-point projection descends to a nonexpansive
retraction of the matching space. Postcomposition preserves the Lipschitz
constant of any extension and gives (1.8) with factor one, simultaneously for
all centers.

For arbitrary sources the existence theorem uses the global extension already
constructed in this library. Its Lipschitz constant depends on Q and the target
dimension n. For a one-dimensional source we obtain the optimal constant one.
For Euclidean sources, `dls_theorem_1_7` in `DLSWhitneyExtension` gives
a constant depending only on the source dimension m and Q.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open Set Metric
open scoped NNReal RealInnerProductSpace
attribute [local instance] matchingMetric

variable {E : Type*} [NormedAddCommGroup E] {Q : ℕ}

/-- Every labeling is optimal against a collapsed configuration. -/
theorem matchingDist_forgetLabels_replicate (a : PiLp 2 (fun _ : Fin Q => E)) (P : E) :
    matchingDist (forgetLabels a) (Sym.replicate Q P) =
      dist a (WithLp.toLp 2 (fun _ : Fin Q => P)) := by
  have hc (i : Fin Q) : sheets (Sym.replicate Q P) i = P := by
    have hm : sheets (Sym.replicate Q P) i ∈ Sym.replicate Q P := by
      change sheets (Sym.replicate Q P) i ∈ (Sym.replicate Q P).val
      rw [← ofFn_sheets]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    exact (Sym.mem_replicate.mp hm).2
  obtain ⟨p,hp⟩ := matchingDist_attained (forgetLabels a) (Sym.replicate Q P)
  obtain ⟨q,hq⟩ := enumeration_perm (a := sheets (forgetLabels a)) (b := a.ofLp)
    (ofFn_sheets (forgetLabels a))
  rw [hp,← hq,PiLp.dist_eq_of_L2]
  simp only [hc, Function.comp_apply]
  exact congrArg Real.sqrt (Equiv.sum_comp q (fun i => dist (a i) P ^ 2))

private theorem projection_dist_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y u v : H}
    (hu : ⟪x - u, v - u⟫ ≤ 0) (hv : ⟪y - v, u - v⟫ ≤ 0) :
    dist u v ≤ dist x y := by
  have h : ‖u - v‖ * ‖u - v‖ ≤ ‖x - y‖ * ‖u - v‖ := by
    rw [← real_inner_self_eq_norm_mul_norm]
    apply le_trans _ (real_inner_le_norm (x - y) (u - v))
    rw [← neg_sub u v,inner_neg_right] at hu
    simp only [inner_sub_left] at hu hv ⊢
    linarith
  rw [dist_eq_norm,dist_eq_norm]
  rcases lt_or_ge 0 ‖u - v‖ with hpos | hz
  · exact le_of_mul_le_mul_right h hpos
  · exact hz.trans (norm_nonneg _)

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A nonempty set of unordered configurations whose full preimage in the
ordered Hilbert space is closed and convex admits a nonexpansive retraction. -/
theorem matching_retraction_of_convex {C : Set (Sym E Q)} (hne : C.Nonempty)
    (hcl : IsClosed (forgetLabels ⁻¹' C)) (hcv : Convex ℝ (forgetLabels ⁻¹' C)) :
    ∃ r : Sym E Q → Sym E Q, LipschitzWith 1 r ∧ (∀ s, r s ∈ C) ∧
      ∀ s ∈ C, r s = s := by
  let H := PiLp 2 (fun _ : Fin Q => E)
  let a : Sym E Q → H := fun s => WithLp.toLp 2 (sheets s)
  have ha (s : Sym E Q) : forgetLabels (a s) = s := Subtype.ext (ofFn_sheets s)
  obtain ⟨s₀,hs₀⟩ := hne
  have hne' : (forgetLabels ⁻¹' C).Nonempty := ⟨a s₀,mem_preimage.mpr ((ha s₀).symm ▸ hs₀)⟩
  choose π hπ hmin using exists_norm_eq_iInf_of_complete_convex hne' hcl.isComplete hcv
  have hvar (x : H) := (norm_eq_iInf_iff_real_inner_le_zero hcv (hπ x)).mp (hmin x)
  refine ⟨fun s => forgetLabels (π (a s)), ?_, fun s => hπ (a s), ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one,one_mul]
    obtain ⟨p,hp⟩ := matchingDist_attained s t
    let e : H ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.piLpCongrLeft 2 ℝ E p.symm
    have he (x : H) : forgetLabels (e x) = forgetLabels x :=
      Subtype.ext (Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm x.ofLp))
    have he' (x : H) : forgetLabels (e.symm x) = forgetLabels x :=
      (he (e.symm x)).symm.trans (congrArg forgetLabels (e.apply_symm_apply x))
    have hu := hvar (a s) (e (π (a t))) (by rw [mem_preimage,he]; exact hπ _)
    have hv := hvar (a t) (e.symm (π (a s))) (by rw [mem_preimage,he']; exact hπ _)
    rw [← e.inner_map_map,map_sub,map_sub,e.apply_symm_apply] at hv
    have hd : dist s t = dist (a s) (e (a t)) :=
      hp.trans (pairingCost_eq (sheets s) (sheets t ∘ p)).symm
    rw [hd,← he (π (a t))]
    exact (matchingDist_le_pairingCost _ _ (a := (π (a s)).ofLp)
      (b := (e (π (a t))).ofLp) rfl rfl).trans (projection_dist_le hu hv)
  · intro s hs
    have h := hvar (a s) (a s) (by rw [mem_preimage,ha]; exact hs)
    have hf := (sub_eq_zero.mp (real_inner_self_nonpos.mp h)).symm
    exact (congrArg forgetLabels hf).trans (ha s)

/-- One nonexpansive map fixes the data set S and takes its values in every
closed ball centered at a collapsed configuration containing S. -/
theorem matching_retraction_preserving_bounds (S : Set (Sym E Q)) (hne : S.Nonempty) :
    ∃ r : Sym E Q → Sym E Q, LipschitzWith 1 r ∧ (∀ s ∈ S, r s = s) ∧
      ∀ (P : E) (R : ℝ), (∀ s ∈ S, matchingDist s (Sym.replicate Q P) ≤ R) →
        ∀ t, matchingDist (r t) (Sym.replicate Q P) ≤ R := by
  let C := ⋂ (P : E) (R : ℝ) (_ : ∀ s ∈ S, matchingDist s (Sym.replicate Q P) ≤ R),
    closedBall (Sym.replicate Q P) R
  have hS : S ⊆ C := by
    intro s hs
    exact mem_iInter.mpr fun _ => mem_iInter.mpr fun _ => mem_iInter.mpr fun h => h s hs
  have hcl : IsClosed C :=
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closedBall
  have hcv : Convex ℝ (forgetLabels ⁻¹' C) := by
    simp only [C,preimage_iInter]
    refine convex_iInter fun P => convex_iInter fun R => convex_iInter fun _ => ?_
    have hpre : forgetLabels ⁻¹' closedBall (Sym.replicate Q P) R =
        closedBall (WithLp.toLp 2 (fun _ : Fin Q => P) : PiLp 2 (fun _ : Fin Q => E)) R := by
      ext x
      rw [mem_preimage,mem_closedBall,mem_closedBall]
      exact iff_of_eq (congrArg (· ≤ R) (matchingDist_forgetLabels_replicate x P))
    rw [hpre]
    exact convex_closedBall _ _
  obtain ⟨r,hr,him,hfix⟩ := matching_retraction_of_convex (hne.mono hS)
    (hcl.preimage forgetLabels_lipschitz.continuous) hcv
  refine ⟨r,hr,fun s hs => hfix s (hS hs),fun P R h t => ?_⟩
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (him t) P) R) h

universe u

/-- Fixed-target version of DLS Theorem 1.7 for arbitrary pseudometric sources.
The bound (1.8) holds with factor one. Quantifying over all upper bounds avoids
suprema of unbounded sets and applies also when the boundary map is unbounded. -/
theorem matching_bounded_lipschitz_extension (Q n : ℕ) :
    ∃ C : ℝ≥0, ∀ (X : Type u) [PseudoMetricSpace X] (B : Set X)
      (f : X → Sym (EuclideanSpace ℝ (Fin n)) Q) (K : ℝ≥0),
      B.Nonempty → LipschitzOnWith K f B →
      ∃ g : X → Sym (EuclideanSpace ℝ (Fin n)) Q, LipschitzWith (C * K) g ∧ EqOn f g B ∧
        ∀ (P : EuclideanSpace ℝ (Fin n)) (R : ℝ),
          (∀ x ∈ B, matchingDist (f x) (Sym.replicate Q P) ≤ R) →
          ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ R := by
  obtain ⟨C,hC⟩ := matching_lipschitz_extension.{u} Q n
  refine ⟨C,fun X _ B f K hB hf => ?_⟩
  obtain ⟨g,hg,hfg⟩ := hC X B f K hf
  obtain ⟨r,hr,hfix,hbound⟩ := matching_retraction_preserving_bounds (f '' B) (hB.image f)
  refine ⟨r ∘ g,by simpa only [one_mul] using hr.comp hg,?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,← hfg hx,hfix _ (mem_image_of_mem f hx)]
  · intro P R h x
    exact hbound P R (forall_mem_image.mpr h) (g x)

/-- DLS Theorem 1.7 on the real line with optimal constant one for every
multiplicity and target dimension. All collapsed-ball estimates hold for the
same extension. The set may be neither open nor closed. -/
theorem matching_line_lipschitz_extension {n : ℕ} {B : Set ℝ}
    {f : ℝ → Sym (EuclideanSpace ℝ (Fin n)) Q} {K : ℝ≥0}
    (hB : B.Nonempty) (hf : LipschitzOnWith K f B) :
    ∃ g : ℝ → Sym (EuclideanSpace ℝ (Fin n)) Q, LipschitzWith K g ∧ EqOn f g B ∧
      ∀ (P : EuclideanSpace ℝ (Fin n)) (R : ℝ),
        (∀ x ∈ B, matchingDist (f x) (Sym.replicate Q P) ≤ R) →
        ∀ x, matchingDist (g x) (Sym.replicate Q P) ≤ R := by
  obtain ⟨_,he⟩ := matching_lipschitz_extension Q n
  obtain ⟨u,hu,hfu⟩ := he ℝ B f K hf
  have hu' : LipschitzOnWith K u B := by
    intro x hx y hy
    rw [← hfu hx,← hfu hy]
    exact hf hx hy
  obtain ⟨v,hv,huv⟩ := matching_extend_closed_line isClosed_closure
    (LipschitzOnWith.closure hu.continuous.continuousOn hu')
  obtain ⟨r,hr,hfix,hbound⟩ := matching_retraction_preserving_bounds (f '' B) (hB.image f)
  refine ⟨r ∘ v,by simpa only [one_mul] using hr.comp hv,?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,← huv (subset_closure hx),← hfu hx,hfix _ (mem_image_of_mem f hx)]
  · intro P R h x
    exact hbound P R (forall_mem_image.mpr h) (v x)

end LeanGeometry.QValued
