module

public import LeanGeometry.Bridges.Kahler.ShrinkerRadialMeasure
import LeanGeometry.Bridges.Kahler.RadialFiberDensity
import LeanGeometry.Geometry.Kahler.PrimitiveBall
import LeanGeometry.Bridges.Kahler.ConeVolume

/-! # The density of the radial projection is the common fiber volume

Use identity charts on the Euclidean base in Xu–Zhang Proposition 3.5.
The weak Levi matrix agrees with one half the identity almost everywhere
on each such ball. Consequently the continuous projected density is
locally constant and takes the actual induced volume of every fiber.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open Real (exp)
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ" => riemannianVolumeMeasure (I := realEuclideanModel n) (M := X)

private theorem restrict_model_density {ν : Measure V(d)} {m : V(d) → ℝ}
    {D : E → ℝ≥0∞} {B : Opens E}
    (hν : ν.map q = volume.withDensity (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y))))
    (hD : ν.restrict (q ⁻¹' (B : Set E)) =
      ((volume.restrict (B : Set E)).withDensity D).map (euclideanModelEquiv d).symm) :
    (volume.restrict (B : Set E)).withDensity D = (volume.restrict (B : Set E)).withDensity
      (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y))) := by
  have hq : Measurable q := (euclideanModelEquiv d).continuous.measurable
  conv_rhs => rw [← restrict_withDensity B.isOpen.measurableSet, ← hν]
  rw [Measure.restrict_map hq B.isOpen.measurableSet, hD, Measure.map_map hq
      (euclideanModelEquiv d).symm.continuous.measurable,
    show q ∘ (euclideanModelEquiv d).symm = id from funext (euclideanModelEquiv d).apply_symm_apply, Measure.map_id]

/-- The Euclidean density is constant. Its value at zero is the mass of
every actual fiber with the restricted form. The volume identity and
the fiber measurements use the same π, at arbitrary scale and dimension. -/
theorem IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {π : X → V(d)} (hd : d ≤ n) (hπ : IsProperMap π) (ho : Function.Surjective π)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (π ∘ e.val.symm) z)
    (hr : regularValues n d π id = univ) (hC : ∀ y, IsPreconnected (π ⁻¹' {y}))
    (rate : Fin d → ℝ)
    (hRate : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ j,
      fderiv ℂ (π ∘ e.val.symm) z (hs.positive.chartGradient f e z) j =
        (rate j : ℂ) * π (e.val.symm z) j)
    (heq : ∀ t x, π (Φ t x) = diagonalFlow (fun j ↦ (rate j : ℂ)) t (π x))
    {c : ℝ} (hRad : TendstoLocallyUniformly
      (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + c))
      (fun x ↦ (a / 2) * ∑ j, ‖π x j‖ ^ 2) atTop)
    (hlog : HasConcaveProjectionDensities hs.positive
      (hs.positive.scalarTransport Φ (a * (n - d : ℕ))) π id d)
    {m : V(d) → ℝ} (hm : Continuous m) (hm₀ : ∀ y, 0 ≤ m y)
    (hmap : letI : MeasurableSpace X := borel X
            letI := hs.complete.sigmaCompactSpace
            (hs.positive.measureOfVolume hs.positive.volume).map (q ∘ π) =
              (volume : Measure E).withDensity (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y)))) :
    (∀ y, m y = m 0) ∧ 0 < m 0 ∧
    (letI : MeasurableSpace X := borel X
     letI := hs.complete.sigmaCompactSpace
     (hs.positive.measureOfVolume hs.positive.volume).map (q ∘ π) =
       ENNReal.ofReal (m 0) • (volume : Measure E)) ∧
    ∀ y : V(d), ∃ (U : Opens X) (hU : Nonempty U), letI := hU; let F := {x : U // π x.val = y}
      Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {y} ∧
      ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
        letI := hK
        ∃ hF : IsManifold 𝓘(ℂ, V(n - d)) ω F, letI := hF
          ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
            (∀ (e : Chart (n - d) F) (j : Chart n U) t,
              t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
              ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
              Function.Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
              ∀ u s, b.val e t ![u,s] =
                (restrictClosed w U).val j (j.val (e.val.symm t).val)
                  ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                    fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
            (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal (m 0) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  obtain ⟨_, _, _, T₀, _, _, _, _, hball⟩ :=
    hs.measure_eq_of_radial_limit hR Φ hγ hd hπ ho hh hr hC rate hRate heq hRad hlog
  let g := OpenPartialHomeomorph.refl V(d)
  let τ : Fin n ≃ Fin d ⊕ Fin (n - d) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Nat.add_sub_of_le hd])
  have hν : ((μ (realMetricOfPositive w hs.positive)).map π).map q =
      volume.withDensity (fun y ↦ ENNReal.ofReal (m ((euclideanModelEquiv d).symm y))) := by
    rw [Measure.map_map (euclideanModelEquiv d).continuous.measurable hπ.continuous.measurable,
      ← hs.positive.measureOfVolume_volume]
    exact hmap
  have hsection (x : X) := exists_regular_inverse_ball τ hπ (continuous_id (X := V(d))) hh
    (achart V(n) x) (mem_chart_source _ _) (g := g)
    ⟨mem_univ _, contDiffAt_id, id, contDiffAt_id, EventuallyEq.rfl⟩
    (show π x ∈ regularValues n d π id by rw [hr]; exact mem_univ _)
  have hloc (y₀ : V(d)) : (∀ᶠ y in 𝓝 y₀, m y = m y₀) ∧ 0 < m y₀ ∧
      ∃ (U : Opens X) (hU : Nonempty U), letI := hU; let F := {x : U // π x.val = y₀}
        Set.range (fun x : F ↦ x.val.val) = π ⁻¹' {y₀} ∧
        ∃ (atlas : ChartedSpace V(n - d) F) (hK : CompactSpace F), letI := atlas
          letI := hK
          ∃ hF : IsManifold 𝓘(ℂ, V(n - d)) ω F, letI := hF
            ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
              (∀ (e : Chart (n - d) F) (j : Chart n U) t,
                t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
                ContDiffAt ℂ ω (fun z ↦ j.val (e.val.symm z).val) t ∧
                Function.Injective (fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t) ∧
                ∀ u s, b.val e t ![u,s] =
                  (restrictClosed w U).val j (j.val (e.val.symm t).val)
                    ![fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t u,
                      fderiv ℂ (fun z ↦ j.val (e.val.symm z).val) t s]) ∧
              (hb.measureOfVolume hb.volume) univ = ENNReal.ofReal (m y₀) := by
    obtain ⟨x, rfl⟩ := ho y₀
    obtain ⟨B, _, R, hx, -, -, -, ⟨δ,hδ,hB⟩, hU, hreg, -⟩ := hsection x
    have hy : q (π x) ∈ B := ((hU x).mp hx).2
    obtain ⟨hβ, ht, U, _, hnU, hσ, hu, C, hC₀, hF, -, hD⟩ :=
      hball g B (achart V(n) x) R ⟨_, δ, hδ, hB⟩ hreg
    have hrad (v : V(d)) : a / 2 * (∑ i, ‖v i‖ ^ 2) / a =
        1 / 2 * ∑ i, ‖v i‖ ^ 2 := by
      rw [div_eq_iff hs.scale_pos.ne']
      ring
    dsimp only [g, OpenPartialHomeomorph.refl_symm] at ht
    simp only [OpenPartialHomeomorph.refl, hrad] at ht
    rw [show g.source ∩ g ⁻¹' (q ⁻¹' (B : Set E)) = q ⁻¹' (B : Set E) from
      univ_inter (q ⁻¹' (B : Set E))] at hD
    have h := eqOn_radial_fiber_density (fun y hy ↦ (hβ y hy).isHermitian) ht
      (hm.comp (euclideanModelEquiv d).symm.continuous).continuousOn
      (fun y _ ↦ hm₀ _) hC₀.le (restrict_model_density (B := B) hν hD)
    have hm' (y) (hy' : q y ∈ B) : m y = C := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using h hy'
    rw [hm' _ hy]
    refine ⟨?_, hC₀, U, hnU, ?_⟩
    · filter_upwards [(B.isOpen.preimage (euclideanModelEquiv d).continuous).eventually_mem hy] with z hz
      exact hm' _ hz
    have hf := hF (q (π x)) hy
    dsimp only at hf
    rw [ContinuousLinearEquiv.symm_apply_apply] at hf
    exact hf
  have hl : IsLocallyConstant m := (IsLocallyConstant.iff_eventually_eq _).mpr fun y ↦ (hloc y).1
  have hk (y) := hl.apply_eq_of_preconnectedSpace y 0
  refine ⟨hk, (hloc 0).2.1, ?_, ?_⟩
  · change (hs.positive.measureOfVolume hs.positive.volume).map (q ∘ π) = _
    rw [hmap]
    simp only [hk, withDensity_const]
  intro y
  have hf := (hloc y).2.2
  rwa [hk y] at hf

end LeanGeometry.Kahler
