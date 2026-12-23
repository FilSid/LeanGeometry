import LeanGeometry.Compat.Varifold.Plane

open MeasureTheory Set LeanGeometry.GMT LeanGeometry.GMT.Varifold
open scoped ENNReal NNReal

namespace P6Independent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U M : Set E}
  {V W : Measure (E × OpenGA.Grassmannian E m)}
  {θ : E → ℝ≥0} {T : E → OpenGA.Grassmannian E m}

-- Whole-domain patches and area integrability on source compacta, without global finiteness.
example (h : RepresentsOn U V M θ T) (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) :
    (∃ F : ℕ → EuclideanSpace ℝ (Fin m) → E,
      (∀ n, ∃ C, LipschitzWith C (F n)) ∧ μHE[m] (M \ ⋃ n, range (F n)) = 0) ∧
    μHE[m] (M ∩ K) < ⊤ ∧ IntegrableOn (fun x ↦ (θ x : ℝ)) (M ∩ K) μHE[m] :=
  ⟨h.rectifiable.exists_lipschitzWith_cover, h.finiteArea K hK hKU,
    (h.integrableDensity.integrableOn_compact_subset hKU hK).mono_set inter_subset_right⟩

theorem weight_ae (h : RepresentsOn U V M θ T) (p : E → Prop) :
    (∀ᵐ x ∂weight V, p x) ↔ ∀ᵐ x ∂μHE[m], x ∈ M → p x := by
  rw [h.weight_eq, ae_withDensity_iff h.measurableDensity.coe_nnreal_ennreal,
    ae_restrict_iff' h.measurableSet]
  constructor
  · intro hp
    filter_upwards [hp] with x hx hm
    exact hx hm (ENNReal.coe_ne_zero.mpr ((h.positive x).mpr hm).ne')
  · intro hp
    filter_upwards [hp] with x hx hm _
    exact hx hm

-- The integer condition excludes zero for almost every position with respect to V's weight.
example (h : IsIntegralOn U V) :
    IsRectifiableOn U V ∧ ∃ M θ T, RepresentsOn U V M θ T ∧
      ∀ᵐ x ∂weight V, ∃ q : ℕ, 0 < q ∧ θ x = q := by
  refine ⟨h.rectifiable, ?_⟩
  obtain ⟨M, θ, T, hr, hint⟩ := h
  refine ⟨M, θ, T, hr, (weight_ae hr _).mpr ?_⟩
  filter_upwards [hint] with x hx hm
  obtain ⟨q, hq⟩ := hx hm
  exact ⟨q, Nat.cast_pos (α := ℝ≥0) |>.mp (hq ▸ (hr.positive x).mpr hm), hq⟩

-- A common spatial marginal determines a unique rectifiable joint measure.
-- Positivity identifies carriers modulo null sets, then unit blow-up determines the field.
theorem determined_by_weight {U' : Set E} (hV : IsRectifiableOn U V) (hW : IsRectifiableOn U' W)
    (hw : weight V = weight W) : V = W := by
  obtain ⟨M, θ, T, h⟩ := hV
  obtain ⟨N, η, S, g⟩ := hW
  have eq (p : E → Prop) : (∀ᵐ x ∂μHE[m], x ∈ M → p x) ↔ ∀ᵐ x ∂μHE[m], x ∈ N → p x := by
    rw [← weight_ae h, ← weight_ae g, hw]
  have hMN : M =ᵐ[μHE[m]] N := by
    have h1 := (eq (· ∈ N)).mpr (Filter.Eventually.of_forall fun _ ↦ id)
    have h2 := (eq (· ∈ M)).mp (Filter.Eventually.of_forall fun _ ↦ id)
    filter_upwards [h1, h2] with x hx hy
    exact ⟨hx, hy⟩
  have hn := Measure.restrict_congr_set hMN
  have he : (fun x ↦ (x, T x)) =ᵐ[weight V] fun x ↦ (x, S x) := by
    refine (weight_ae h _).mpr ?_
    filter_upwards [h.tangent, g.tangent, hMN] with x hx hy he hm
    have hT := hx hm
    have hS := hy (he.mp hm)
    rw [HasUnitTangentAt, hn] at hT
    exact Prod.ext rfl (HasFlatTangentAt.unique hT hS).1
  calc
    V = (weight V).map (fun x ↦ (x, T x)) := by rw [h.weight_eq]; exact h.graph
    _ = (weight V).map (fun x ↦ (x, S x)) := Measure.map_congr he
    _ = W := by rw [hw, g.weight_eq]; exact g.graph.symm

-- A Dirac joint measure in positive rank has no representation, at any point or domain.
example (hm : 0 < m) (P : OpenGA.Grassmannian E m) (x : E) :
    ¬ IsRectifiableOn U (Measure.dirac (x, P)) := by
  rintro ⟨M, θ, T, h⟩
  have hz : μHE[m] ({x} : Set E) = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top hm {x}).resolve_right (by simp)
  have hv : weight (Measure.dirac (x, P)) {x} = 0 := by
    rw [h.weight_eq]
    exact withDensity_absolutelyContinuous _ _ (le_zero_iff.mp (Measure.restrict_le_self _ |>.trans hz.le))
  simp [weight] at hv

-- The explicit plane argument in the empty example is precisely a nonemptiness requirement.
example : IsIntegralOn U (0 : Measure (E × OpenGA.Grassmannian E m)) ↔
    IsOpen U ∧ Nonempty (OpenGA.Grassmannian E m) := by
  constructor
  · rintro ⟨M, θ, T, h, _⟩
    exact ⟨h.varifold.1, ⟨T 0⟩⟩
  · rintro ⟨hU, ⟨P⟩⟩
    exact isIntegralOn_zero hU P

example (hm : Module.finrank ℝ E < m) : ¬ IsRectifiableOn U V := by
  rintro ⟨M, θ, T, h⟩
  have hd := (T 0).plane.finrank_le
  rw [(T 0).finrank_plane] at hd
  exact hm.not_ge hd

#print axioms determined_by_weight
end P6Independent
-- Joined to Integral.lean by wrong.sh. The only import is the public Plane module.
open LeanGeometry.Compat

namespace P6Independent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

theorem wrong_plane (P Q : OpenGA.Grassmannian E m) (hne : P ≠ Q) :
    let V := planeVarifold P
    let W := (weight V).map (fun x ↦ (x, Q))
    IsIntegralOn univ V ∧ IsOn univ W ∧ weight W = weight V ∧ ¬ IsRectifiableOn univ W := by
  intro V W
  have hV := isIntegralOn_planeVarifold P
  have hw : weight W = weight V := by
    change weight ((weight V).map (fun x ↦ (x, Q))) = weight V
    rw [weight, Measure.map_map measurable_fst (show Measurable (fun x : E ↦ (x, Q)) from measurable_id.prodMk measurable_const)]
    exact Measure.map_id
  have hon := (isStationaryOn_planeVarifold P).1
  refine ⟨hV, ⟨isOpen_univ, by rw [hw]; exact hon.2.1,
    fun K hK hKU ↦ by rw [hw]; exact hon.2.2 K hK hKU⟩, hw, ?_⟩
  intro hr
  have he : W = V := determined_by_weight hr hV.rectifiable hw
  have hp : ∀ᵐ p ∂V, p.2 = P := by
    change ∀ᵐ p ∂planeVarifold P, p.2 = P
    rw [planeVarifold]
    refine (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurable_snd (measurableSet_singleton P))).mpr ?_
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have hq : ∀ᵐ p ∂V, p.2 = Q := by
    rw [← he]
    refine (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurable_snd (measurableSet_singleton Q))).mpr ?_
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  have : (ae V).NeBot := ae_neBot.mpr (planeVarifold_ne_zero P)
  obtain ⟨p, hp, hq⟩ := (hp.and hq).exists
  exact hne (hp.symm.trans hq)

abbrev Ambient := EuclideanSpace ℝ (Fin 2)
noncomputable def axis (i : Fin 2) : OpenGA.Grassmannian Ambient 1 :=
  ⟨Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}, by
    apply finrank_span_singleton
    simp⟩

theorem separated_in_R2 :
    ∃ V W : Measure (Ambient × OpenGA.Grassmannian Ambient 1),
      IsIntegralOn univ V ∧ IsOn univ W ∧ weight W = weight V ∧ ¬ IsRectifiableOn univ W := by
  have hne : axis 0 ≠ axis 1 := by
    intro he
    have hmem : EuclideanSpace.single 0 (1 : ℝ) ∈ (axis 0).plane :=
      Submodule.subset_span (mem_singleton _)
    rw [he] at hmem
    change EuclideanSpace.single 0 (1 : ℝ) ∈
      Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have := congrArg (fun v : Ambient ↦ v 0) hc
    simp at this
  exact ⟨_, _, wrong_plane (axis 0) (axis 1) hne⟩

#print axioms separated_in_R2
end P6Independent
