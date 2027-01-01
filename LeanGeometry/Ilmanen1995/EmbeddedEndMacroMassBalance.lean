module

public import LeanGeometry.Ilmanen1995.EmbeddedEndMacroSubsequence
import all LeanGeometry.Ilmanen1995.EmbeddedEndMacroSubsequence
import all LeanGeometry.Ilmanen1995.EmbeddedEndOperatorTilt
import all LeanGeometry.Ilmanen1995.EmbeddedEndTransverseGraphs
import all LeanGeometry.Ilmanen1995.BlowupAtlasMacroComponents
import all LeanGeometry.Ilmanen1995.BlowupAtlasRadialPunctureFilling
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UrysohnsLemma

/-! # Unconditional Theorem 2 Assembly (Ilmanen 1995, Part 8)

Connects `EmbeddedEndMacroSubsequence`'s macroscopic unit-component extraction
along spatial blowup sequences to:
1. `rescaled_component_sum_eq_restrict`: exact local sum equality
   `C_W.restrict (Prod.fst ⁻¹' ball x₀ R) = ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R)`
   under vague convergence.
2. `macro_components_sum_ball_mass_bounds`: matching lower ball-mass bounds for
   every limit component `C l` on `ball x₀ s` by pigeonhole.
3. `macro_component_limits_with_sum_and_lower_bound`: end-to-end packaging along
   any spatial blowup sequence `r n → 0⁺` at an isolated concentration point `q ∈ Q`.
4. `isSmoothEmbeddedShrinkerAt_of_punctured_decomp_eventually`: corollary turning
   `HasEmbeddedPuncturedDecomposition W Q` for small `ε > 0` into everywhere
   smoothness on `(surfaceVarifoldMass W).support`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology ProperImmersedSurfaceSlice
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

section LocalSumVagueLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Rescaling identity for `IsLocalComponentSum.restrict`: if `V` is a local
component sum of `W` on `ball (q + r • x₀) (r * R)`, then the rescaled
varifolds agree as a sum on `Prod.fst ⁻¹' ball x₀ R`. -/
private theorem parabolicRescale_restrict_eq_sum
    {W : Measure (SurfaceVarifoldPoint E)} {m₀ : ℕ}
    {V : Fin m₀ → Measure (SurfaceVarifoldPoint E)}
    {q x₀ : E} {r R : ℝ} (hr : 0 < r)
    (hsum : IsLocalComponentSum W V (ball (q + r • x₀) (r * R))) :
    (parabolicSurfaceVarifoldRescale q r W).restrict (Prod.fst ⁻¹' ball x₀ R) =
      ∑ l, (parabolicSurfaceVarifoldRescale q r (V l)).restrict (Prod.fst ⁻¹' ball x₀ R) := by
  let g : SurfaceVarifoldPoint E → SurfaceVarifoldPoint E := fun p ↦ (r⁻¹ • (p.1 - q), p.2)
  have hg_meas : Measurable g :=
    (((continuous_fst.sub continuous_const).const_smul r⁻¹).prodMk continuous_snd).measurable
  have hpre : g ⁻¹' (Prod.fst ⁻¹' ball x₀ R) = Prod.fst ⁻¹' ball (q + r • x₀) (r * R) := by
    ext p
    change r⁻¹ • (p.1 - q) ∈ ball x₀ R ↔ p.1 ∈ ball (q + r • x₀) (r * R)
    rw [← preimage_ball_parabolicRescale q x₀ hr]
    rfl
  have hU : MeasurableSet (Prod.fst ⁻¹' ball x₀ R : Set (SurfaceVarifoldPoint E)) :=
    isOpen_ball.measurableSet.preimage measurable_fst
  ext B hB
  rw [Measure.restrict_apply hB, parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
    Measure.map_apply hg_meas (hB.inter hU), preimage_inter, hpre,
    ← Measure.restrict_apply (hg_meas hB), hsum.restrict, sum_apply, Finset.mul_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Measure.restrict_apply hB, parabolicSurfaceVarifoldRescale, smul_apply, smul_eq_mul,
    Measure.map_apply hg_meas (hB.inter hU), preimage_inter, hpre,
    ← Measure.restrict_apply (hg_meas hB)]

/-- If two regular measures on a locally compact, second-countable Hausdorff
space have identical integrals against all compactly supported continuous
functions with `tsupport f ⊆ U` (`U` open), then their restrictions to `U`
coincide. -/
private theorem restrict_eq_of_integral_eq_on_open
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [μ.OuterRegular] [ν.OuterRegular]
    {U : Set X} (hUo : IsOpen U)
    (heq : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ.restrict U = ν.restrict U := by
  have hle_open : ∀ {α β : Measure X} [IsFiniteMeasureOnCompacts α] [IsFiniteMeasureOnCompacts β]
      [α.OuterRegular] [β.OuterRegular],
      (∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
        ∫ x, f x ∂α = ∫ x, f x ∂β) →
      ∀ O : Set X, IsOpen O → O ⊆ U → α O ≤ β O := by
    intro α β _ _ _ _ hαβ O hOo hOU
    rw [hOo.measure_eq_iSup_isCompact α]
    refine iSup₂_le fun K hKO ↦ iSup_le fun hK ↦ ?_
    obtain ⟨O', hO'o, hKO', hcl_sub, hcl_comp⟩ := exists_open_between_and_isCompact_closure hK hOo hKO
    obtain ⟨f, hfK, hfO', hc, h01⟩ := exists_continuous_one_zero_of_isCompact hK
      hO'o.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKO')
    have hf_tsupp_cl : tsupport f ⊆ closure O' := by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      by_contra hnot
      have hxO' : x ∉ O' := fun h ↦ hnot (subset_closure h)
      exact hx (hfO' hxO')
    have hf_tsupp_U : tsupport f ⊆ U := hf_tsupp_cl.trans (hcl_sub.trans hOU)
    have hαK : α K ≤ ENNReal.ofReal (∫ x, f x ∂α) :=
      (f.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
        (.of_forall fun x ↦ (h01 x).1) (fun x hx ↦ (hfK hx).ge)
    have hβO : ENNReal.ofReal (∫ x, f x ∂β) ≤ β O := by
      have hfin_cl : β (closure O') < ⊤ := hcl_comp.measure_lt_top
      have hbound : ∫ x, f x ∂β ≤ ∫ x, (closure O').indicator (fun _ : X ↦ (1 : ℝ)) x ∂β := by
        refine integral_mono (f.continuous.integrable_of_hasCompactSupport hc)
          ((integrable_indicator_iff isClosed_closure.measurableSet).mpr
            (integrableOn_const hfin_cl.ne)) ?_
        intro x
        by_cases hx : x ∈ closure O'
        · rw [indicator_of_mem hx]; exact (h01 x).2
        · rw [indicator_of_notMem hx]
          have hx0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hf_tsupp_cl h))
          exact hx0.le
      calc ENNReal.ofReal (∫ x, f x ∂β)
          ≤ ENNReal.ofReal (∫ x, (closure O').indicator (fun _ : X ↦ (1 : ℝ)) x ∂β) :=
            ENNReal.ofReal_le_ofReal hbound
        _ = β (closure O') := by
            rw [integral_indicator_const _ isClosed_closure.measurableSet, smul_eq_mul, mul_one,
              Measure.real, ENNReal.ofReal_toReal hfin_cl.ne]
        _ ≤ β O := measure_mono hcl_sub
    rw [hαβ f f.continuous hc hf_tsupp_U] at hαK
    exact hαK.trans hβO
  have heq_open : ∀ O : Set X, IsOpen O → μ.restrict U O = ν.restrict U O := by
    intro O hOo
    rw [Measure.restrict_apply hOo.measurableSet, Measure.restrict_apply hOo.measurableSet]
    exact le_antisymm
      (hle_open heq (O ∩ U) (hOo.inter hUo) inter_subset_right)
      (hle_open (fun f hf hc hs ↦ (heq f hf hc hs).symm) (O ∩ U) (hOo.inter hUo) inter_subset_right)
  have hle_dir : ∀ {α β : Measure X} [IsFiniteMeasureOnCompacts α] [IsFiniteMeasureOnCompacts β]
      [α.OuterRegular] [β.OuterRegular],
      (∀ O : Set X, IsOpen O → α.restrict U O = β.restrict U O) →
      ∀ B : Set X, MeasurableSet B → α.restrict U B ≤ β.restrict U B := by
    intro α β _ _ _ _ hO_eq B hB
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
    have houter := Set.measure_eq_iInf_isOpen (μ := β) (B ∩ U)
    rw [houter]
    refine le_iInf fun O ↦ le_iInf fun hBUO ↦ le_iInf fun hOo ↦ ?_
    calc α (B ∩ U) ≤ α (O ∩ U) := measure_mono (subset_inter hBUO inter_subset_right)
      _ = α.restrict U O := (Measure.restrict_apply hOo.measurableSet).symm
      _ = β.restrict U O := hO_eq O hOo
      _ = β (O ∩ U) := Measure.restrict_apply hOo.measurableSet
      _ ≤ β O := measure_mono inter_subset_left
  ext B hB
  exact le_antisymm (hle_dir heq_open B hB) (hle_dir (fun O hO ↦ (heq_open O hO).symm) B hB)

/-- **Local sum equality under vague convergence**: if `V n` is a local
component sum of `W` on `ball (q + r n • x₀) (r n * R)` for all `n`, and the
rescaled measures converge vaguely to `C_W` and `C l` respectively, then
`C_W.restrict (Prod.fst ⁻¹' ball x₀ R) = ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R)`. -/
public theorem rescaled_component_sum_eq_restrict
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {m₀ : ℕ} {V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E)}
    {C : Fin m₀ → Measure (SurfaceVarifoldPoint E)} [∀ l, (C l).Regular]
    {q x₀ : E} {r : ℕ → ℝ} {R : ℝ}
    (hr : ∀ n, 0 < r n)
    (htW : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (htC : ∀ l, VagueMeasureTendsto
      (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) (V n l)) atTop (C l))
    (hsum : ∀ n, IsLocalComponentSum W (V n) (ball (q + r n • x₀) (r n * R))) :
    C_W.restrict (Prod.fst ⁻¹' ball x₀ R) =
      ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R) := by
  let U : Set (SurfaceVarifoldPoint E) := Prod.fst ⁻¹' ball x₀ R
  have hUo : IsOpen U := isOpen_ball.preimage continuous_fst
  let _ : IsFiniteMeasureOnCompacts (∑ l, C l) :=
    ⟨fun K hK ↦ by
      rw [sum_apply]
      exact ENNReal.sum_lt_top.mpr fun l _ ↦ hK.measure_lt_top⟩
  have hres := restrict_eq_of_integral_eq_on_open (μ := C_W) (ν := ∑ l, C l) hUo ?_
  · rw [hres]
    ext B hB
    rw [Measure.restrict_apply hB, sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun l _ ↦ (Measure.restrict_apply hB).symm
  · intro f hf hc hsupp
    have hstep : ∀ n,
        ∫ p, f p ∂(parabolicSurfaceVarifoldRescale q (r n) W) =
          ∑ l, ∫ p, f p ∂(parabolicSurfaceVarifoldRescale q (r n) (V n l)) := by
      intro n
      have hres_n := parabolicRescale_restrict_eq_sum (hr n) (hsum n)
      have hzero_on : ∀ μ : Measure (SurfaceVarifoldPoint E),
          ∫ p, f p ∂μ = ∫ p, f p ∂(μ.restrict U) := by
        intro μ
        rw [← integral_indicator hUo.measurableSet]
        congr 1; ext p
        by_cases hp : p ∈ U
        · simp [indicator_of_mem hp]
        · have hf0 : f p = 0 := image_eq_zero_of_notMem_tsupport (fun hmem ↦ hp (hsupp hmem))
          simp [indicator_of_notMem hp, hf0]
      rw [hzero_on, hres_n]
      have hint_l : ∀ l ∈ (Finset.univ : Finset (Fin m₀)),
          Integrable f ((parabolicSurfaceVarifoldRescale q (r n) (V n l)).restrict U) := by
        intro l _
        let _ : (V n l).Regular := (hsum n).1 l
        let _ := isFiniteMeasureOnCompacts_parabolicSurfaceVarifoldRescale q (hr n) (V n l)
        exact (hf.integrable_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
      rw [integral_finsetSum_measure hint_l]
      exact Finset.sum_congr rfl fun l _ ↦ (hzero_on _).symm
    have heq_real : ∫ p, f p ∂C_W = ∑ l, ∫ p, f p ∂(C l) :=
      tendsto_nhds_unique (htW f hf hc)
        ((tendsto_finsetSum Finset.univ fun l _ ↦ htC l f hf hc).congr (fun n ↦ (hstep n).symm))
    rw [heq_real]
    have hint_C : ∀ l ∈ (Finset.univ : Finset (Fin m₀)), Integrable f (C l) := fun l _ ↦
      hf.integrable_of_hasCompactSupport hc
    rw [integral_finsetSum_measure hint_C]

/-- **Lower ball-mass bound by pigeonhole**: if `C_W` and `C : Fin m₀ → Measure`
agree as a sum on `Prod.fst ⁻¹' ball x₀ R`, `C_W` has exact ball mass
`m₀ * π * s²` on `ball x₀ s` (`s ∈ Ioo 0 R`), and each component `C l` has upper
ball mass `≤ π * (1 + η_H) * s²`, then every component satisfies the matching
lower bound `π * (1 - (m₀ - 1) * η_H) * s² ≤ surfaceVarifoldMass (C l) (ball x₀ s)`. -/
public theorem macro_components_sum_ball_mass_bounds
    {C_W : Measure (SurfaceVarifoldPoint E)} {m₀ : ℕ}
    {C : Fin m₀ → Measure (SurfaceVarifoldPoint E)}
    {x₀ : E} {R η_H : ℝ} (hη_pos : 0 < η_H) (_hη_small : ((m₀ : ℝ) - 1) * η_H < 1)
    (hres : C_W.restrict (Prod.fst ⁻¹' ball x₀ R) =
      ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ R))
    (hMass : ∀ s ∈ Ioo (0 : ℝ) R,
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2))
    (hub : ∀ l : Fin m₀, ∀ s ∈ Ioo (0 : ℝ) R,
      surfaceVarifoldMass (C l) (ball x₀ s) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2)) :
    ∀ l : Fin m₀, ∀ s ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal (Real.pi * (1 - ((m₀ : ℝ) - 1) * η_H) * s ^ 2) ≤
        surfaceVarifoldMass (C l) (ball x₀ s) := by
  intro l s hs
  have hm1 : 1 ≤ m₀ := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ by
    have := l.isLt; omega)
  have hsum_mass : ∑ j : Fin m₀, surfaceVarifoldMass (C j) (ball x₀ s) =
      ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2) := by
    rw [← hMass s hs]
    have hsub : Prod.fst ⁻¹' ball x₀ s ⊆ (Prod.fst ⁻¹' ball x₀ R : Set (SurfaceVarifoldPoint E)) :=
      preimage_mono (ball_subset_ball hs.2.le)
    have hBm : MeasurableSet (Prod.fst ⁻¹' ball x₀ s : Set (SurfaceVarifoldPoint E)) :=
      isOpen_ball.measurableSet.preimage measurable_fst
    have hres_eq : ∀ (μ : Measure (SurfaceVarifoldPoint E)),
        μ (Prod.fst ⁻¹' ball x₀ s) =
          μ.restrict (Prod.fst ⁻¹' ball x₀ R) (Prod.fst ⁻¹' ball x₀ s) := fun μ ↦ by
      rw [Measure.restrict_apply hBm, inter_eq_left.mpr hsub]
    rw [surfaceVarifoldMass, Measure.map_apply measurable_fst isOpen_ball.measurableSet,
      hres_eq C_W, hres, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hres_eq (C j), surfaceVarifoldMass,
      Measure.map_apply measurable_fst isOpen_ball.measurableSet]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin m₀ ↦ surfaceVarifoldMass (C j) (ball x₀ s)) (Finset.mem_univ l)
  rw [hsum_mass] at hsplit
  have htail_le : ∑ j ∈ Finset.univ.erase l, surfaceVarifoldMass (C j) (ball x₀ s) ≤
      ENNReal.ofReal (((m₀ : ℝ) - 1) * (Real.pi * (1 + η_H) * s ^ 2)) := by
    calc ∑ j ∈ Finset.univ.erase l, surfaceVarifoldMass (C j) (ball x₀ s)
        ≤ ∑ _j ∈ Finset.univ.erase l, ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hub j s hs
      _ = ((Finset.univ.erase l).card : ℝ≥0∞) * ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((m₀ : ℝ) - 1) * (Real.pi * (1 + η_H) * s ^ 2)) := by
          have hcard : (Finset.univ.erase l).card = m₀ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            Nat.cast_sub hm1, Nat.cast_one]
  have hreal_fin_l : surfaceVarifoldMass (C l) (ball x₀ s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hub l s hs)
  have hreal_tail_fin : ∑ j ∈ Finset.univ.erase l, surfaceVarifoldMass (C j) (ball x₀ s) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htail_le
  have hsum_real : (surfaceVarifoldMass (C l) (ball x₀ s)).toReal +
      (∑ j ∈ Finset.univ.erase l, surfaceVarifoldMass (C j) (ball x₀ s)).toReal =
      (m₀ : ℝ) * Real.pi * s ^ 2 := by
    have := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hreal_fin_l hreal_tail_fin,
      ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  have htail_real : (∑ j ∈ Finset.univ.erase l, surfaceVarifoldMass (C j) (ball x₀ s)).toReal ≤
      ((m₀ : ℝ) - 1) * (Real.pi * (1 + η_H) * s ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (by
      have hm1r : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm1
      positivity [show (0 : ℝ) ≤ (m₀ : ℝ) - 1 by linarith]) htail_le
  have hlow_real : Real.pi * (1 - ((m₀ : ℝ) - 1) * η_H) * s ^ 2 ≤
      (surfaceVarifoldMass (C l) (ball x₀ s)).toReal := by
    nlinarith [hη_pos, Real.pi_pos, sq_pos_of_pos hs.1]
  exact (ENNReal.ofReal_le_ofReal hlow_real).trans_eq (ENNReal.ofReal_toReal hreal_fin_l)

/-- **Combined macroscopic unit-component limit package along a spatial blowup sequence**:
chains `eventually_macro_unit_components_along_seq`,
`rescaled_macro_components_subseq_limit`, `rescaled_component_sum_eq_restrict`,
and `macro_components_sum_ball_mass_bounds`. -/
public theorem macro_component_limits_with_sum_and_lower_bound
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {S : ℕ → ProperImmersedSurfaceSlice M E}
    {W C_W : Measure (SurfaceVarifoldPoint E)} [W.Regular] [C_W.Regular]
    {Λ : Measure E} [Λ.Regular]
    {q x₀ : E} {r₁ a₀ η_H : ℝ} {r : ℕ → ℝ} {m₀ : ℕ}
    (hr₁ : 0 < r₁) (hΛ_fin : Λ (ball q r₁) ≠ ⊤)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hx₀ : ‖x₀‖ = 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) (1 / 16))
    (hm₀ : 0 < m₀) (hη_pos : 0 < η_H) (hη_le : η_H ≤ 1)
    (hη_small : ((m₀ : ℝ) - 1) * η_H < 1)
    (hSmooth : ∀ i, ContMDiff IP 𝓘(ℝ, E) ∞ (S i).position)
    (hV : VagueMeasureTendsto (fun i ↦ (S i).varifold) atTop W)
    (hΛ : VagueMeasureTendsto (fun i ↦ (S i).curvatureEnergyMeasure) atTop Λ)
    (ht : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r n) W) atTop C_W)
    (hMass : ∀ s ∈ Ioo (0 : ℝ) (4 * a₀),
      surfaceVarifoldMass C_W (ball x₀ s) = ENNReal.ofReal ((m₀ : ℝ) * Real.pi * s ^ 2)) :
    ∃ (δ_in : ℝ) (_ : δ_in ∈ Ioo (0 : ℝ) (1 / 2))
      (φ : ℕ → ℕ) (V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E))
      (C : Fin m₀ → Measure (SurfaceVarifoldPoint E)),
      StrictMono φ ∧
      (∀ l, (C l).Regular) ∧
      (∀ n, IsLocalComponentSum W (V n) (ball (q + r (φ n) • x₀) (a₀ * r (φ n) * δ_in))) ∧
      (∀ l, VagueMeasureTendsto
        (fun n ↦ parabolicSurfaceVarifoldRescale q (r (φ n)) (V n l)) atTop (C l)) ∧
      C_W.restrict (Prod.fst ⁻¹' ball x₀ (a₀ * δ_in)) =
        ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ (a₀ * δ_in)) ∧
      (∀ l, ∀ z ∈ closedBall x₀ (a₀ * δ_in), ∀ s ∈ Ioo (0 : ℝ) (a₀ * δ_in),
        surfaceVarifoldMass (C l) (ball z s) ≤ ENNReal.ofReal (Real.pi * (1 + η_H) * s ^ 2)) ∧
      (∀ l, ∀ s ∈ Ioo (0 : ℝ) (a₀ * δ_in),
        ENNReal.ofReal (Real.pi * (1 - ((m₀ : ℝ) - 1) * η_H) * s ^ 2) ≤
          surfaceVarifoldMass (C l) (ball x₀ s)) := by
  obtain ⟨δ_in, hδ_in, hev⟩ := eventually_macro_unit_components_along_seq hr₁ hΛ_fin hr hzero
    hx₀ ha₀ hm₀ hη_pos hη_le hSmooth hV hΛ ht hMass
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  let r' : ℕ → ℝ := fun n ↦ r (n + N)
  have hr' : ∀ n, 0 < r' n := fun n ↦ hr (n + N)
  have ht' : VagueMeasureTendsto (fun n ↦ parabolicSurfaceVarifoldRescale q (r' n) W) atTop C_W :=
    ht.comp (tendsto_add_atTop_nat N)
  choose V₀ hV₀_sum hV₀_ub using fun n ↦ hN (n + N) (Nat.le_add_left N n)
  obtain ⟨C, ψ, hψ, hCr, hConv, hCub⟩ :=
    rescaled_macro_components_subseq_limit hr' ha₀.1 hδ_in.1 hη_pos ht' hV₀_sum hV₀_ub
  let φ : ℕ → ℕ := fun n ↦ ψ n + N
  have hφ : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ hab) N
  let V : ℕ → Fin m₀ → Measure (SurfaceVarifoldPoint E) := fun n ↦ V₀ (ψ n)
  let _ : ∀ l, (C l).Regular := hCr
  have hsum_eq : C_W.restrict (Prod.fst ⁻¹' ball x₀ (a₀ * δ_in)) =
      ∑ l, (C l).restrict (Prod.fst ⁻¹' ball x₀ (a₀ * δ_in)) :=
    rescaled_component_sum_eq_restrict (fun n ↦ hr' (ψ n)) (ht'.comp hψ.tendsto_atTop) hConv
      (fun n ↦ by
        simpa only [show r' (ψ n) * (a₀ * δ_in) = a₀ * r' (ψ n) * δ_in by ring] using
          hV₀_sum (ψ n))
  have hClow := macro_components_sum_ball_mass_bounds hη_pos hη_small hsum_eq
    (fun s hs ↦ hMass s ⟨hs.1, by nlinarith [hs.2, hδ_in.2, ha₀.1]⟩)
    (fun l s hs ↦ hCub l x₀ (mem_closedBall_self (by positivity [ha₀.1, hδ_in.1])) s hs)
  exact ⟨δ_in, hδ_in, φ, V, C, hφ, hCr, fun n ↦ hV₀_sum (ψ n), hConv, hsum_eq, hCub, hClow⟩

/-- Corollary turning an eventually-valid `HasEmbeddedPuncturedDecomposition W Q`
statement into global smoothness at every point of `(surfaceVarifoldMass W).support`. -/
public theorem isSmoothEmbeddedShrinkerAt_of_punctured_decomp_eventually
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    {_F : ℝ × M → E} {_σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {_k _t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d _C : ℝ} {B : ℝ → ℝ}
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hdec : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      HasEmbeddedPuncturedDecomposition W Q) :
    ∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p := by
  let _ : W.Regular := h.2.1
  obtain ⟨_, Q, _, hQ⟩ := hdec.exists
  exact hQ.smooth_everywhere h.2.2.2.2.1

end LocalSumVagueLimit

end LeanGeometry.Ilmanen1995
