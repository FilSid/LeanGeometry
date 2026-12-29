module

public import LeanGeometry.Bridges.Kahler.DirectImage
public import LeanGeometry.Bridges.Kahler.HorizontalTranslationOrdered
public import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import LeanGeometry.Geometry.Kahler.DirectFamilyTranslation
import LeanGeometry.Geometry.Kahler.HorizontalBackwardSubmersion

/-! # Anticanonical direct image of a coordinate projection

On the shrinker, holomorphic translations along complete coordinate
gradients give a trivialization with the actual compact zero fiber.
We apply the rank-one curvature estimate before any metric product
identification. The same map appears in the norm and the pushforward.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Function Set MeasureTheory
open scoped Manifold ContDiff

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
local notation "N(" Z ")" => {x // Z x = 0}

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] {w : ↥(closedForms n X)}

/-- Global frame formula over the whole affine base. The trivialization
is holomorphic in both variables, with no metric compatibility required. -/
theorem exists_directImage_of_compact_trivialization [T2Space X] [SigmaCompactSpace X]
    (hw : IsPositiveForm w) {N : Type*} [TopologicalSpace N] [ChartedSpace V(r) N]
    [IsManifold I(r) ω N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {b : ↥(closedForms r N)} (hb : IsPositiveForm b)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (T : V(d) × N ≃ₜ X)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hR : ContMDiff I(n) (I(d).prod I(r)) ω T.symm)
    (Z : X → V(d)) (hbase : ∀ y x, Z (T (y,x)) = y) :
    ∃ C : ℝ, 0 < C ∧ ∀ Θ : PositiveVolume n X,
      (∀ (q : Chart n X) z, z ∈ q.val.target →
        ∀ u, 0 ≤ (ricciVolume Θ).val q z ![u,I • u]) →
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace N := borel N
      let m := fun y ↦ C * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
        hT.contMDiffOn hR.contMDiffOn Θ y (fun _ ↦ trivial))).real univ
      ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
        (hw.measureOfVolume Θ).map (euclideanModelEquiv d ∘ Z) =
          (volume : Measure E(d)).withDensity
            (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let t := T.toOpenPartialHomeomorph
  have hs : t.source = (univ : Set V(d)) ×ˢ univ := by
    rw [Homeomorph.toOpenPartialHomeomorph_source, univ_prod_univ]
  have hz (x : X) : (T.symm x).1 = Z x := by
    have h := hbase (T.symm x).1 (T.symm x).2
    rw [Prod.mk.eta, T.apply_symm_apply] at h
    exact h.symm
  have hZ : Measurable Z := (T.symm.continuous.fst.congr hz).measurable
  obtain ⟨C,hC,h⟩ := exists_directImage_of_trivialization hw hb P t hs hT.contMDiffOn
    hR.contMDiffOn Z hZ (fun x _ ↦ hz x)
  refine ⟨C,hC,fun Θ hn ↦ ?_⟩
  obtain ⟨M,hM,hp,hμ⟩ := h Θ (fun q z hz _ ↦ hn q z hz)
  let m := fun y ↦ C * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
    hT.contMDiffOn hR.contMDiffOn Θ y (fun _ ↦ trivial))).real univ
  have he : M = m := funext fun y ↦ (hp y (mem_univ _)).1
  rw [he] at hM hp hμ
  rw [show t.target = univ from rfl, Measure.restrict_univ, preimage_univ, indicator_univ] at hμ
  exact ⟨contDiffOn_univ.mp hM,fun y ↦ (hp y (mem_univ _)).2,hμ⟩

variable [T3Space X] {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The actual projection onto parallel holomorphic coordinates has a
smooth positive volume density with semipositive Chern curvature. The
zero fiber only needs to be compact. Its connectedness is a consequence
of the translation construction and connectedness of the total space. -/
theorem IsKahlerRicciShrinker.exists_directImage_of_coordinates [ConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hRic : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hs.positive.ricci.val e z ![v,I • v])
    (s r : Fin d → FunR) (Z : X → V(d)) [CompactSpace N(Z)]
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hI : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hs.positive.chartGradient (r i) e z = I • hs.positive.chartGradient (s i) e z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hs.positive.chartRealGradient (r i) e) y v = 0)
    (hss : ∀ i j x, hs.positive.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (hrr : ∀ i j x, hs.positive.gradientPair (r i) (r j) x = if i = j then 1 else 0)
    (hsr : ∀ i j x, hs.positive.gradientPair (s i) (r j) x = 0)
    (hdZ : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hs.positive.chartGradient (s i) e z) = Pi.single i 1) :
    letI := hs.complete.sigmaCompactSpace
    ConnectedSpace N(Z) ∧
    ∃ c : ChartedSpace V(n - d) N(Z), letI := c
    ∃ hm : IsManifold I(n - d) ω N(Z), letI := hm
    ∃ (b : ↥(closedForms (n - d) N(Z))) (hb : IsPositiveForm b)
      (P : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(Z) ≃ₜ X),
      (∀ y x, Z (T (y,x)) = y) ∧ (∀ x, T (0,x) = x.val) ∧
      ∃ (hT : ContMDiff (I(d).prod I(n - d)) I(n) ω T)
        (hR : ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm) (C : ℝ), 0 < C ∧
        letI : MeasurableSpace X := borel X
        letI : MeasurableSpace N(Z) := borel N(Z)
        let m := fun y ↦ C * (hb.measureOfVolume (directFiberVolume P T.toOpenPartialHomeomorph
          hT.contMDiffOn hR.contMDiffOn hs.positive.volume y (fun _ ↦ trivial))).real univ
        ContDiff ℝ ∞ m ∧ (∀ y, 0 < m y ∧ ∀ v, 0 ≤ -(localDDC (Real.log ∘ m) y ![v,I • v])) ∧
          (hs.positive.measureOfVolume hs.positive.volume).map (euclideanModelEquiv d ∘ Z) =
            (volume : Measure E(d)).withDensity
              (fun p ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm p))) := by
  let := hs.complete.sigmaCompactSpace
  obtain ⟨A,B,hA,hB,hAB,hBA,hZA,hZB,ha,hb',h0⟩ :=
    hs.positive.exists_ordered_translations hs.complete s r Z hZ hI hpar hrot hss hrr hsr
  obtain ⟨hM,hsub⟩ := holomorphic_submersion_of_coordinate_gradients hs.positive s Z hhol hdZ
  have hzero : 0 ∈ Set.range Z := by
    let x := Classical.arbitrary X
    exact ⟨B (Z x) x, (hZB _ _).trans (sub_self _)⟩
  obtain ⟨c,P,hm,_,Q,hQ,b,hb,_⟩ := exists_shrinker_zero_fiber hs hM hsub hzero
  let _ : ChartedSpace V(n - d) N(Z) := c
  let _ : IsManifold I(n - d) ω N(Z) := hm
  obtain ⟨T,ht,hp,_,hT,hR⟩ :=
    exists_trivialization_of_translations Z hM Q hQ A B hA hB hAB hBA hZA hZB
      (fun y e q z hz hq ↦ (ha y e q z hz hq).1)
      (fun y e q z hz hq ↦ (hb' y e q z hz hq).1)
  let hconn : ConnectedSpace N(Z) := (Prod.snd_surjective.comp T.symm.surjective).connectedSpace
    (continuous_snd.comp T.symm.continuous)
  obtain ⟨C,hC,h⟩ := exists_directImage_of_compact_trivialization hs.positive hb P T hT hR Z hp
  exact ⟨hconn,c,hm,b,hb,P,T,hp,fun x ↦ (ht 0 x).trans (h0 _),hT,hR,C,hC,
    h hs.positive.volume hRic⟩

end LeanGeometry.Kahler
