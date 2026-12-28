module

public import LeanGeometry.Bridges.Kahler.PrimitiveCriterion
public import LeanGeometry.Bridges.Kahler.PrimitiveLocal
public import LeanGeometry.Bridges.Kahler.PrimitiveAtlas
public import LeanGeometry.Geometry.Kahler.PrimitiveBall
import LeanGeometry.Bridges.Kahler.TransportRestriction

/-! # Determinant equality from regular projected densities

A regular point supplies a section and a regular base ball. All the
volume estimates on that ball use its entire inverse image. The same
ambient density is used on every ball, so restriction of the evolved
metric and projection of its density are compared before applying the
local log-concavity argument.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n d r m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    [T2Space X] {w : ↥(closedForms n X)}
    {π : X → Y} {i : Y → Fin m → ℂ}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" Z "," a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := Z) (realMetricOfPositive a h)

/-- If the regular locus has full measure, positive determinant on
regular sections and log-concavity for the normalized projected
volumes give the horizontal determinant equality in every chart. -/
theorem horizontalVolumeEquality_of_regular_projection (hw : IsPositiveForm w) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a)
    (hΦ : ∀ (s : ℝ) (e f : Chart n X) z, z ∈ e.val.target → Φ s (e.val.symm z) ∈ f.val.source →
      DifferentiableAt ℂ (f.val ∘ Φ s ∘ e.val.symm) z)
    (p : ℝ → FunR) (G : X → ℝ) (hp₀ : p 0 = 0)
    (hlim : TendstoLocallyUniformly (fun t x ↦ p t x) (fun x ↦ G x / a) atTop)
    (hd : ∀ (t : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (p t ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z u v =
          Real.exp (-2 * a * t) * w.val e z ![u,v] + localDDC (p t ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let M (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v)
      Antitone M ∧ ∀ t, 0 ≤ M t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hdim : 0 < d)
    (hπ : IsProperMap π) (hi : Continuous i)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((i ∘ π) ∘ e.val.symm) z)
    (hregular : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      π ((euclideanChart e).symm y) ∈ regularValues n d π i)
    (H : Y → ℝ) (hH : ContinuousOn H (regularValues n d π i))
    (hG : ∀ x, π x ∈ regularValues n d π i → G x = H (π x))
    (hpos : HasPositiveSectionLimits w Φ a π i d)
    (ρ : ℝ → X → ℝ)
    (hρ : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ t ≥ 0,
      (Real.exp (-2 * a * t) ^ r)⁻¹ * (rescaledMetricMatrix w Φ a e z t).det.re =
        ρ t (e.val.symm z) * (metricMatrix w e z).det.re)
    (hlog : HasConcaveProjectionDensities hw ρ π i d) :
    HasHorizontalVolumeEquality w Φ a σ := by
  have hn : d ≤ n := by
    have h := Fintype.card_congr σ
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
    exact h.symm ▸ Nat.le_add_right d r
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show d - 1 ≤ _ by simpa using (Nat.sub_le d 1).trans hn)
  obtain ⟨T,_,hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show d ≤ _ by simpa using hn)
  let D := {x : X // π x ∈ regularValues n d π i}
  have hlocal (x : D) : ∃ U : Opens X, x.val ∈ U ∧
      ∀ y : U, ∀ᵐ z ∂volume.restrict (potentialDomain (achart V(n) y) ⊤),
        letI : Nonempty U := ⟨y⟩
        let v := (euclideanModelEquiv n).symm z
        ∃ (J : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin d) (Fin d) ℂ),
          Function.Injective J.mulVec ∧
          let L := limUnder atTop (rescaledMetricMatrix w Φ a (achart V(n) y.val) v)
          let W := metricMatrix (restrictClosed w U) (achart V(n) y) v
          let M := (Jᴴ * W * J).submatrix σ.symm σ.symm
          (Jᴴ * L * J).submatrix σ.symm σ.symm = fromBlocks β 0 0 0 ∧
          M.det.re = M.toBlocks₂₂.det.re * β.det.re := by
    let e := achart V(n) x.val
    obtain ⟨g,hg⟩ := x.property.1
    obtain ⟨B,U,R,hx,_,hconn,hfin,⟨δ,hδ,hball⟩,hU,hB,hrange,hproper,hsub⟩ :=
      exists_regular_inverse_ball σ hπ hi hh e (mem_chart_source _ _) hg x.property
    let : Nonempty U := ⟨⟨x.val,hx⟩⟩
    let u := fun z : U ↦ g (π z.val)
    have : SigmaCompactSpace U := by
      have : LocallyCompactSpace B := B.isOpen.locallyCompactSpace
      let K := fun l ↦ Subtype.val '' compactCovering B l
      have hk : ⋃ l, K l = (B : Set E) := by
        simp only [K,← image_iUnion,iUnion_compactCovering,image_univ]
        exact Subtype.range_coe_subtype
      refine SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨fun l ↦ (q ∘ u) ⁻¹' K l,
        fun l ↦ hproper (K l) ((isCompact_compactCovering B l).image continuous_subtype_val)
          (by rintro _ ⟨v,_,rfl⟩; exact v.property),?_⟩
      rw [← preimage_iUnion,hk]
      exact eq_univ_of_forall hrange
    let b := fun y : E ↦ H (g.symm ((euclideanModelEquiv d).symm y)) / a
    have hb : ContinuousOn b B :=
      (hH.comp (g.continuousOn_symm.comp (euclideanModelEquiv d).symm.continuous.continuousOn
        (fun y hy ↦ (hB y hy).1)) (fun y hy ↦ (hB y hy).2.1)).div_const a
    have hbu (z : U) : G z.val / a = b (q (u z)) := by
      have h := (hB _ (hrange z)).2.1
      dsimp only at h
      rw [(euclideanModelEquiv d).symm_apply_apply,g.left_inv ((hU _).mp z.property).1] at h
      unfold b u
      rw [(euclideanModelEquiv d).symm_apply_apply,g.left_inv ((hU _).mp z.property).1,hG _ h]
    have hbR (y : E) (hy : y ∈ B) : G (e.val.symm (R ((euclideanModelEquiv d).symm y))) / a =
        b y := by
      obtain ⟨_,hr,_,_,_,he⟩ := hB y hy
      rw [hG _ (he.symm ▸ hr),he]
    have hball' : ∃ y δ, 0 < δ ∧ (B : Set E) = Metric.ball y δ := ⟨_,δ,hδ,hball⟩
    obtain ⟨f,hf,hc,hv⟩ := hlog g B U hball' (fun y hy ↦
      ⟨(hB y hy).1,(hB y hy).2.1,(hB y hy).2.2.1⟩) hU
    refine ⟨U,hx,ae_frame_of_section hw Φ ha hΦ p _ hp₀ hlim hd hm σ hdim S T hS hT U u
      (fun e z hz ↦ (hsub e z hz).1) (fun e z hz ↦ (hsub e z hz).2)
      B hproper hrange hconn hfin b hb hbu e R (fun y hy ↦
        ⟨(hB y hy).2.2.2.1,(hB y hy).2.2.2.2.1.of_le (by simp)⟩)
      hbR (hpos g B e R hball' hB) f hf hc ?_⟩
    let : MeasurableSpace U := borel U
    let : BorelSpace U := ⟨rfl⟩
    have hu : Measurable (q ∘ u) := by
      refine ((euclideanModelEquiv d).continuous.comp (f := u) ?_).measurable
      exact continuous_iff_continuousAt.mpr fun z ↦
        (g.continuousAt ((hU z.val).mp z.property).1).comp (f := π ∘ (Subtype.val : U → X))
          (hπ.continuous.comp continuous_subtype_val).continuousAt
    intro t ht ε A hA
    have hm' := hw.withDensity_restricted_primitive Φ a t (p t)
      (fun e z hz ↦ (hd t e z hz).2) U
      (c := (ε ^ r)⁻¹) (inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le _))
      (ρ := ρ t) (fun e z hz _ ↦ hρ e z hz t ht) hA
    have hv' := hv t ht
    rw [hm'] at hv'
    exact (Measure.map_smul _ hu.aemeasurable).symm.trans hv'
  choose U hx hlocal' using hlocal
  refine horizontalVolumeEquality_of_cover hw Φ a hΦ hm σ U ?_ hlocal'
  intro e
  filter_upwards [hregular e] with y hy
  exact ⟨⟨_,hy⟩,hx _⟩

end LeanGeometry.Kahler
