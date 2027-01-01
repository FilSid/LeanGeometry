module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Morse.Deformation.Normalized
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smooth transport between levels of a proper submersion to an interval

Compact interior bands suffice. The local flows are cutoffs of the same normalized
gradient field, so the transports, including their smooth germs, agree on overlaps.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology TauCeti
open scoped ContDiff Manifold Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    {f : X → ℝ} {a b : ℝ}

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem exists_descending_field (hf : ContMDiff IE IR ∞ f)
    (hreg : ∀ x, mvfderiv IE f x ≠ 0) :
    ∃ Y : (x : X) → TangentSpace IE x,
      ContMDiff IE (IE).tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle IE X)) ∧
      ∀ x, mvfderiv IE f x (Y x) < 0 := by
  let _ := ChartedSpace.locallyCompactSpace E X
  have _ : IsManifold IE ((∞ : ℕ∞ω) + 1) X := by simpa using (inferInstance : IsManifold IE ∞ X)
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := IE) (n := ⊤) (F := E)
    (E := fun x : X ↦ TangentSpace IE x)
  let _ : Bundle.RiemannianBundle (fun x : X ↦ TangentSpace IE x) := ⟨g.toRiemannianMetric⟩
  let _ (x : X) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun x : X ↦ TangentSpace IE x) x
  let _ := Bundle.instInnerProductSpaceReal (E := fun x : X ↦ TangentSpace IE x)
  have _ : IsContMDiffRiemannianBundle IE ∞ E (fun x : X ↦ TangentSpace IE x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  refine ⟨fun x ↦ -TauCeti.Manifold.mgradient IE f x, ?_, fun x ↦ ?_⟩
  · exact TauCeti.Manifold.contMDiff_neg_mgradient (by simpa using hf)
  · have hne : TauCeti.Manifold.mgradient IE f x ≠ 0 := by
      intro h
      exact hreg x ((TauCeti.Manifold.mgradient_eq_zero_iff (I := IE) (f := f) (x := x)).mp h)
    rw [map_neg, ← TauCeti.Manifold.inner_mgradient]
    exact neg_neg_of_pos (g.pos x _ hne)

omit [SecondCountableTopology X] in
private theorem transport_band (hf : ContMDiff IE IR ∞ f)
    {Y : (x : X) → TangentSpace IE x}
    (hY : ContMDiff IE (IE).tangent ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle IE X)))
    (hd : ∀ x, mvfderiv IE f x (Y x) < 0)
    (hc : IsCompact (f ⁻¹' Icc a b)) :
    ∃ (Z : (x : X) → TangentSpace IE x) (φ : Flow ℝ X),
      ContMDiff IE (IE).tangent ∞ (fun x ↦ (⟨x, Z x⟩ : TangentBundle IE X)) ∧
      (∀ x, f x ∈ Ioo a b → Z x = (-mvfderiv IE f x (Y x))⁻¹ • Y x) ∧
      ContMDiff ((IR).prod IE) IE ∞ (fun p : ℝ × X ↦ φ p.1 p.2) ∧
      (∀ x, IsMIntegralCurve (fun t ↦ φ t x) Z) ∧
      ∀ x, f x ∈ Ioo a b → ∀ t, f x - t ∈ Ioo a b → f (φ t x) = f x - t := by
  obtain ⟨Z, hZ, _, ⟨_, _, hU, hZU⟩, φ, hφ, hcurve, hanti, hsub⟩ :=
    exists_flow_apply_eq_sub_of_mvfderiv_lt_zero hf hY hc (fun x _ _ ↦ hd x)
  refine ⟨Z, φ, hZ, fun x hx ↦ hZU x (hU (Ioo_subset_Icc_self hx)), hφ, hcurve, ?_⟩
  intro x hx t ht
  by_cases h : 0 ≤ t
  · exact hsub x t h ht.1.le hx.2.le
  have hs : ∀ y s, f y = f x → 0 < s → f (φ s y) < f x := by
    intro y s hy hpos
    let d := min s (f x - a)
    have hd' : 0 < d := lt_min hpos (sub_pos.mpr hx.1)
    have heq := hsub y d hd'.le (by linarith [show d ≤ f x - a from min_le_right _ _])
      (hy.trans_le hx.2.le)
    exact (hanti y (show d ≤ s from min_le_left _ _)).trans_lt (by linarith)
  have heq := φ.apply_neg_eq_add_of_apply_eq_sub hf.continuous
    (fun y ↦ (hanti y).antitoneOn _)
    (fun y s hs hys hyb ↦ hsub y s hs (hx.1.le.trans hys) hyb) hs rfl
    (neg_nonneg.mpr (le_of_not_ge h)) (by linarith [ht.2] : f x + -t ≤ b)
  simpa [sub_eq_add_neg] using heq


/-- Regular proper levels over an open interval admit smooth transport from every
point to every level. The two transport identities give a product trivialization
with any one level. -/
public theorem exists_smooth_level_transport (hf : ContMDiff IE IR ∞ f)
    (hreg : ∀ x, mvfderiv IE f x ≠ 0) (hr : ∀ x, f x ∈ Ioo a b)
    (hc : ∀ c d : ℝ, a < c → d < b → IsCompact (f ⁻¹' Icc c d)) :
    ∃ T : ℝ × X → X, ContMDiffOn ((IR).prod IE) IE ∞ T (Ioo a b ×ˢ univ) ∧
      (∀ s ∈ Ioo a b, ∀ x, f (T (s, x)) = s) ∧ (∀ x, T (f x, x) = x) ∧
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ x, T (s, T (t, x)) = T (s, x)) := by
  obtain ⟨Y, hY, hd⟩ := exists_descending_field hf hreg
  let V (x : X) := (-mvfderiv IE f x (Y x))⁻¹ • Y x
  have hV : ContMDiff IE (IE).tangent 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle IE X)) := by
    intro x
    obtain ⟨c, hac, hcx⟩ := exists_between (hr x).1
    obtain ⟨d, hxd, hdb⟩ := exists_between (hr x).2
    obtain ⟨Z, _, hZ, he, _⟩ := transport_band hf hY hd (hc c d hac hdb)
    refine ((hZ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) x).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show f x ∈ Ioo c d from ⟨hcx, hxd⟩))] with y hy
    exact congrArg (fun w ↦ (⟨y, w⟩ : TangentBundle IE X)) (he y hy).symm
  let T : ℝ × X → X := fun p ↦ maximalIntegralCurve V p.2 (f p.2 - p.1)
  have hband (c d : ℝ) (hac : a < c) (hdb : d < b) :
      ∃ φ : Flow ℝ X, ContMDiff ((IR).prod IE) IE ∞ (fun p : ℝ × X ↦ φ p.1 p.2) ∧
        ∀ x, f x ∈ Ioo c d → ∀ s ∈ Ioo c d,
          T (s, x) = φ (f x - s) x ∧ f (T (s, x)) = s := by
    obtain ⟨Z, φ, _, he, hφ, hcurve, hsub⟩ := transport_band hf hY hd (hc c d hac hdb)
    refine ⟨φ, hφ, fun x hx s hs ↦ ?_⟩
    let W := Ioo (f x - d) (f x - c)
    have hm (t : ℝ) (ht : t ∈ W) : f x - t ∈ Ioo c d :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcurve' : IsMIntegralCurveOn (fun t ↦ φ t x) V W := by
      intro t ht
      have h := (hcurve x t).hasMFDerivWithinAt (s := W)
      have hy : f (φ t x) ∈ Ioo c d := (hsub x hx t (hm t ht)).symm ▸ hm t ht
      rw [he _ hy] at h
      exact h
    have h0 : 0 ∈ W := ⟨sub_neg.mpr hx.2, sub_pos.mpr hx.1⟩
    have ht : f x - s ∈ W := ⟨sub_lt_sub_left hs.2 _, sub_lt_sub_left hs.1 _⟩
    have heq : T (s, x) = φ (f x - s) x :=
      hcurve'.eqOn_maximalIntegralCurve hV h0 (Flow.map_zero_apply φ x) ht
    exact ⟨heq, by rw [heq, hsub x hx _ (hm _ ht), sub_sub_cancel]⟩
  have hbnd (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (x : X) :
      ∃ c d : ℝ, a < c ∧ d < b ∧ s ∈ Ioo c d ∧ t ∈ Ioo c d ∧ f x ∈ Ioo c d := by
    obtain ⟨c, hac, hl⟩ := exists_between (lt_min hs.1 (lt_min ht.1 (hr x).1))
    obtain ⟨d, hu, hdb⟩ := exists_between (max_lt hs.2 (max_lt ht.2 (hr x).2))
    simp only [lt_min_iff] at hl
    simp only [max_lt_iff] at hu
    exact ⟨c, d, hac, hdb, ⟨hl.1, hu.1⟩, ⟨hl.2.1, hu.2.1⟩, hl.2.2, hu.2.2⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, x⟩ ⟨hs, _⟩
    obtain ⟨c, d, hac, hdb, hs', _, hx⟩ := hbnd s s hs hs x
    obtain ⟨φ, hφ, h⟩ := hband c d hac hdb
    have hsm : ContMDiff ((IR).prod IE) IE ∞
        (fun p : ℝ × X ↦ φ (f p.2 - p.1) p.2) :=
      hφ.comp (((hf.comp contMDiff_snd).sub contMDiff_fst).prodMk contMDiff_snd)
    refine (ContMDiffAt.congr_of_eventuallyEq (hsm (s, x)) ?_).contMDiffWithinAt
    filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.preimage hf.continuous)).mem_nhds
      (show (s, x) ∈ Ioo c d ×ˢ (f ⁻¹' Ioo c d) from ⟨hs', hx⟩)] with y hy
    exact (h y.2 hy.2 y.1 hy.1).1
  · intro s hs x
    obtain ⟨c, d, hac, hdb, hs', _, hx⟩ := hbnd s s hs hs x
    obtain ⟨_, _, h⟩ := hband c d hac hdb
    exact (h x hx s hs').2
  · intro x
    obtain ⟨c, d, hac, hdb, _, _, hx⟩ := hbnd _ _ (hr x) (hr x) x
    obtain ⟨φ, _, h⟩ := hband c d hac hdb
    rw [(h x hx _ hx).1, sub_self, Flow.map_zero_apply]
  · intro s hs t ht x
    obtain ⟨c, d, hac, hdb, hs', ht', hx⟩ := hbnd s t hs ht x
    obtain ⟨φ, _, h⟩ := hband c d hac hdb
    obtain ⟨heq, he⟩ := h x hx t ht'
    have hy : f (T (t, x)) ∈ Ioo c d := he.symm ▸ ht'
    rw [(h _ hy s hs').1, he, heq, (h x hx s hs').1, ← Flow.map_add]
    congr 1
    ring

end LeanGeometry.Ilmanen1995
