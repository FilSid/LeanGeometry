module

import LeanGeometry.Bridges.Kahler.ShrinkerRadialFiberVolume
import LeanGeometry.Bridges.Kahler.ShrinkerJointProjection
import LeanGeometry.Bridges.Kahler.ConeVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory Filter Set TopologicalSpace Function
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold Matrix.Norms.Elementwise

attribute [local instance] realEuclideanModel_manifold

local notation "V(" j ")" => (Fin j → ℂ)
local notation "E(" j ")" => EuclideanSpace ℂ (Fin j)
local notation "I(" j ")" => 𝓘(ℂ, V(j))
local notation "μ(" m "," Y "," b "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel m) (M := Y) (realMetricOfPositive b h)

universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

theorem affine_joint_fiber_volume_review (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    letI : MeasurableSpace X := borel X
    letI := hs.complete.sigmaCompactSpace
    ∃ (d : ℕ) (Φ : Flow ℝ X) (π : X → V(d)) (m : V(d) → ℝ) (C : ℝ),
      let M := μ(n,X,w,hs.positive)
      let q := euclideanModelEquiv d
      let ν₀ := (volume : Measure E(d)).map q.symm
      d ≤ n ∧ IsProperMap π ∧ Surjective π ∧ ContMDiff I(n) I(d) ω π ∧
      (∀ x, Surjective (mfderiv I(n) I(d) π x)) ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t => Φ t x) univ) ∧
      (∀ t x, π (Φ t x) = diagonalFlow (fun _ => (a : ℂ)) t (π x)) ∧
      ContDiff ℝ ∞ m ∧
      M.map (q ∘ π) = (volume : Measure E(d)).withDensity
        (fun y => ENNReal.ofReal (m (q.symm y))) ∧
      0 < C ∧ (∀ y, m y = C) ∧ M.map π = ENNReal.ofReal C • ν₀ ∧
      (∀ s : ℝ, M.map π = ENNReal.ofReal (Real.exp (-2 * a * d * s)) •
        (M.map π).map (diagonalFlow (fun _ : Fin d => (a : ℂ)) (-s))) ∧
      (∃ (N : Type u) (_ : TopologicalSpace N) (_ : CompactSpace N) (_ : ConnectedSpace N)
          (φ : X ≃ₜ V(d) × N), (∀ x, (φ x).1 = π x) ∧
          ∀ y, φ '' (π ⁻¹' {y}) = {y} ×ˢ (univ : Set N)) ∧
      (∀ s ≥ 0, ∃ (A : ↥(closedForms n X)) (hA : IsPositiveForm A),
        (∀ (e : Chart n X) z, z ∈ e.val.target →
          metricMatrix A e z = rescaledMetricMatrix w Φ a e z s) ∧
        ENNReal.ofReal (Real.exp (2 * a * (n - d : ℕ) * s)) • (μ(n,X,A,hA).map π) =
          ENNReal.ofReal C • ν₀) ∧
      ∀ y : V(d), ∃ (U : Opens X) (hu : Nonempty U),
        letI := hu
        let F := {x : U // π x.val = y}
        BijOn (fun x : F => x.val.val) univ (π ⁻¹' {y}) ∧
        ∃ (atlas : ChartedSpace V(n - d) F) (hk : CompactSpace F), letI := atlas
          letI := hk
          ∃ hF : IsManifold I(n - d) ω F, letI := hF
            ConnectedSpace F ∧ ∃ (b : ↥(closedForms (n - d) F)) (hb : IsPositiveForm b),
              (∀ (e : Chart (n - d) F) (j : Chart n U) t,
                t ∈ e.val.target → (e.val.symm t).val ∈ j.val.source →
                let ι := fun z => j.val (e.val.symm z).val
                ContDiffAt ℂ ω ι t ∧ Injective (fderiv ℂ ι t) ∧
                  ∀ u v, b.val e t ![u,v] = (restrictClosed w U).val j (ι t)
                    ![fderiv ℂ ι t u, fderiv ℂ ι t v]) ∧
              (letI : MeasurableSpace F := borel F
               μ(n - d,F,b,hb) univ = ENNReal.ofReal C) := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := hs.complete.sigmaCompactSpace
  obtain ⟨d, Φ, π, hd, hγ, hπ, ho, hm, hh, hsπ, hf, hr, hRate, heq, ⟨c, hRad⟩,
    m, hsm, hp, hmap, _, _, _, hlog, _, ⟨htransport, hvol⟩, _, _, _, _, _, _, _,
    N, t, _, hK, hconn, _, _, _, _, _, φ, _, _, _, _, hφ, hslice, _⟩ :=
    hs.exists_aligned_joint_projection hR
  obtain ⟨hmconst, hpos, hconstant, hall⟩ :=
    hs.fiber_volume_eq_of_radial_limit hR Φ hγ hd hπ ho hh hr (fun y => (hf y).2.2)
      (fun _ => a) hRate heq hRad hlog hsm.continuous (fun y => (hp y).le) hmap
  let q := euclideanModelEquiv d
  have he : μ(n,X,w,hs.positive).map π =
      ENNReal.ofReal (m 0) • (volume : Measure E(d)).map q.symm := by
    rw [← hs.positive.measureOfVolume_volume]
    have h := congrArg (Measure.map q.symm) hconstant
    rw [Measure.map_smul _ q.symm.continuous.measurable.aemeasurable, Measure.map_map q.symm.continuous.measurable
      (q.continuous.comp hπ.continuous).measurable] at h
    simpa only [comp_def, q, ContinuousLinearEquiv.symm_apply_apply] using h
  refine ⟨d, Φ, π, m, m 0, hd, hπ, ho, hm, hsπ, hγ, heq, hsm, ?_, hpos, hmconst, he,
    htransport, ⟨N, t, hK, hconn, φ, hφ, hslice⟩, ?_, ?_⟩
  · rw [← hs.positive.measureOfVolume_volume]
    exact hmap
  · intro s hs₀
    obtain ⟨A, hA, hmat, hn⟩ := hvol s hs₀
    exact ⟨A, hA, hmat, hn.trans he⟩
  intro y
  obtain ⟨U, hu, hfull, atlas, hk, hF, hconn, b, hb, hpull, hmass⟩ := hall y
  refine ⟨U, hu, ?_, atlas, hk, hF, hconn, b, hb, hpull, ?_⟩
  · refine ⟨fun x _ => x.property, ?_, ?_⟩
    · intro x _ z _ hx
      exact Subtype.ext (Subtype.ext hx)
    · unfold SurjOn
      rw [image_univ, hfull]
  · rw [← hb.measureOfVolume_volume]
    exact hmass

assert_no_sorry affine_joint_fiber_volume_review
#print axioms affine_joint_fiber_volume_review
#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.fiber_volume_eq_of_radial_limit
