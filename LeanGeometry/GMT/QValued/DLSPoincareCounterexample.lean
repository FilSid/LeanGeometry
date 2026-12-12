module

public import LeanGeometry.GMT.QValued.DLSCuspSobolev
public import LeanGeometry.GMT.QValued.DLSFlatSobolev
public import LeanGeometry.GMT.QValued.DLSPoincareRiemannian
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Why DLS 2.12 / 4.9 use compactness in Step 5

If bounded means only finite intrinsic diameter in an arbitrary potentially
incomplete ambient Riemannian manifold, the statement fails. Take as both
ambient manifold and open domain the flat cusp 0 < x < 1, |y| < x³. Its
relative boundary is empty. The line segment from (2/3, 0) to each point
lies inside it, giving finite intrinsic diameter. The single sheet x⁻² is
in W¹,¹, yet no translation is in L².
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter TopologicalSpace TauCeti Metric
open scoped ENNReal Manifold Bundle TauCeti
attribute [local instance] dls_flat_continuous

namespace DLSCusp
local notation "X" => Source 2
local notation "J" => 𝓘(ℝ, X)

private theorem radial_bound (y : domain) :
    _root_.Manifold.riemannianEDist J (⟨center,center_mem⟩ : domain) y ≤
      ‖center - (y : X)‖ₑ := by
  classical
  let c : domain := ⟨center,center_mem⟩
  let γ := AffineMap.lineMap (k := ℝ) center (y : X)
  let δ (t : ℝ) : domain := if h : γ t ∈ domain then ⟨γ t,h⟩ else c
  have he : EqOn (Subtype.val ∘ δ) γ (Icc 0 1) := by
    intro t ht
    have h : γ t ∈ domain := by
      rw [show γ t = _ from AffineMap.lineMap_apply_module center (y : X) t]
      exact star y.property (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    simp [δ,h]
  have hδ : ContMDiffOn 𝓘(ℝ, ℝ) J 1 δ (Icc 0 1) := by
    apply (TauCeti.ContMDiffOn.subtypeVal_comp_iff domain _ (Icc 0 1)).mp
    apply ContMDiffOn.congr _ he
    exact contMDiffOn_iff_contDiffOn.mpr (AffineMap.contDiff_lineMap _ _).contDiffOn
  have h0 : δ 0 = c := Subtype.ext ((he (left_mem_Icc.mpr zero_le_one)).trans
    (by simp [γ,c]))
  have h1 : δ 1 = y := Subtype.ext ((he (right_mem_Icc.mpr zero_le_one)).trans
    (by simp [γ]))
  apply (_root_.Manifold.riemannianEDist_le_pathELength hδ h0 h1 zero_le_one).trans_eq
  rw [TauCeti.Manifold.pathELength_subtypeVal_comp hδ,_root_.Manifold.pathELength_congr he]
  exact TauCeti.Manifold.pathELength_lineMap _ _

/-- The diameter bound uses the induced intrinsic Riemannian distance. -/
theorem finite_diameter :
    ∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ x y : domain, _root_.Manifold.riemannianEDist J x y ≤ R := by
  obtain ⟨C,hC⟩ := isBounded_iff.mp bounded
  have hr (y : domain) : _root_.Manifold.riemannianEDist J
      (⟨center,center_mem⟩ : domain) y ≤ ENNReal.ofReal C := by
    apply (radial_bound y).trans
    rw [← ofReal_norm,← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hC center_mem y.property)
  refine ⟨ENNReal.ofReal C + ENNReal.ofReal C,by finiteness,fun x y =>
    _root_.Manifold.riemannianEDist_triangle.trans (add_le_add ?_ (hr y))⟩
  rw [_root_.Manifold.riemannianEDist_comm]
  exact hr x

end DLSCusp

open DLSCusp in
set_option maxHeartbeats 800000 in
/-- If relative compactness is omitted, a metric-bounded connected Lipschitz
domain in a flat 2-manifold can violate (2.11) and (4.16) for p = 1, Q = n = 1. -/
theorem dls_poincare_bounded_counterexample :
    ∃ V : Opens (Source 2),
      IsOpen (univ : Set V) ∧ IsConnected (univ : Set V) ∧
      IsDLSRiemannianLipschitzDomain 1 (univ : Set V) ∧ ¬ IsCompact (closure (univ : Set V)) ∧
      (∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ x y : V, _root_.Manifold.riemannianEDist 𝓘(ℝ, Source 2) x y ≤ R) ∧
      ∃ f : V → Sym (Source 1) 1,
        MemDLSRiemannianSobolev dlsFlatFrame univ 1 f ∧
        ∀ T, ¬ MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent 2 1)
          (riemannianVolume 𝓘(ℝ, Source 2) V) := by
  let a : domain := ⟨center,center_mem⟩
  have : ConnectedSpace domain := isConnected_iff_connectedSpace.mp DLSCusp.connected
  have hl : IsDLSRiemannianLipschitzDomain 1 (univ : Set domain) := by
    intro x hx
    simp at hx
  let f := DLSCusp.map ∘ (Subtype.val : domain → Source 2)
  have hs := euclidean_sobolev.flatManifold a
  have hn (T : Sym (Source 1) 1) :
      ¬ MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent 2 1)
        (riemannianVolume 𝓘(ℝ, Source 2) domain) := by
    have he : dlsSobolevExponent 2 1 = 2 := by
      apply NNReal.eq
      unfold dlsSobolevExponent
      rw [NNReal.coe_div,NNReal.coe_sub (by norm_num)]
      norm_num
    obtain ⟨b,hb⟩ := euclidean_sobolev.2.2
    rw [he,ENNReal.coe_ofNat]
    exact fun h => no_center T ((dls_flat_memLp_iff a (hb.2 T).1.aestronglyMeasurable).mp h)
  refine ⟨domain,isOpen_univ,isConnected_univ,hl,?_,finite_diameter,f,hs,hn⟩
  intro hk
  obtain ⟨C,_,hc⟩ := dls_proposition_4_9 1 1 isOpen_univ isConnected_univ hk hl
    (p := 1) le_rfl (by norm_num)
  obtain ⟨_,_,_,_,_,T,hT,_⟩ := hc dlsFlatFrame f (by simpa using hs)
  exact hn T (by simpa only [Measure.restrict_univ] using hT)

end LeanGeometry.QValued
