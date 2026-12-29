module

public import LeanGeometry.Geometry.Kahler.PrimitiveFiberMetric
public import LeanGeometry.Geometry.Kahler.PrimitiveOpenForm

/-! # The auxiliary Kähler form on fibers of an open restriction

In the induced charts the restricted density and its Ricci form agree
with their ambient values. The soliton form equation therefore gives
the positive auxiliary fiber form on the open set.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter TopologicalSpace
open scoped ContDiff Manifold Topology

local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    {w : ↥(closedForms n X)}

namespace IsPositiveForm

/-- The determinant density of the restricted form agrees with the
ambient density in a chart inducing the open chart. -/
theorem volume_restrictClosed_density (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U]
    (e : Chart n U) (g : Chart n X) (he : e.val = g.val.subtypeRestr hU)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (positive_restrictClosed hw U).volume.density e z = hw.volume.density g z := by
  have hg : z ∈ g.val.target :=
    g.val.subtypeRestr_target_subset hU (by rwa [← he])
  rw [(positive_restrictClosed hw U).volume_apply e hz, hw.volume_apply g hg]
  unfold metricMatrix
  rw [restrictClosed_chart w e g he hz]

variable [IsManifold I(n) ω X]

/-- The Ricci form of the restricted determinant density has the
ambient expression in the same local coordinates. -/
theorem ricci_restrictClosed_chart (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U]
    (e : Chart n U) (g : Chart n X) (he : e.val = g.val.subtypeRestr hU)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (positive_restrictClosed hw U).ricci.val e z = hw.ricci.val g z := by
  have hg : z ∈ g.val.target :=
    g.val.subtypeRestr_target_subset hU (by rwa [← he])
  change (ricciVolume (positive_restrictClosed hw U).volume).val e z =
    (ricciVolume hw.volume).val g z
  rw [ricciVolume_apply _ e hz, ricciVolume_apply _ g hg]
  congr 1
  refine localDDC_congr ((e.val.open_target.eventually_mem hz).mono fun t ht ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, hw.volume_restrictClosed_density U e g he ht]

/-- Scaling a density by an ambient potential and then computing Ricci
agrees chartwise with scaling by its restriction on the open set. -/
theorem ricciVolume_scale_restrictClosed_chart (hw : IsPositiveForm w) (U : Opens X) [hU : Nonempty U]
    (p : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯) (e : Chart n U) (g : Chart n X) (he : e.val = g.val.subtypeRestr hU)
    {z : V(n)} (hz : z ∈ e.val.target) :
    (ricciVolume (scaleVolume (positive_restrictClosed hw U).volume (primitiveOn U p))).val e z =
      (ricciVolume (scaleVolume hw.volume p)).val g z := by
  have hg : z ∈ g.val.target :=
    g.val.subtypeRestr_target_subset hU (by rwa [← he])
  rw [ricciVolume_apply _ e hz, ricciVolume_apply _ g hg]
  congr 1
  refine localDDC_congr ((e.val.open_target.eventually_mem hz).mono fun t ht ↦ ?_)
  have htg : t ∈ (g.val.subtypeRestr hU).target := by rwa [← he]
  have hinv : (e.val.symm t).val = g.val.symm t := by
    rw [he]
    exact g.val.subtypeRestr_symm_apply hU htg
  change Real.log (Real.exp (p (e.val.symm t).val) * (positive_restrictClosed hw U).volume.density e t) =
    Real.log (Real.exp (p (g.val.symm t)) * hw.volume.density g t)
  rw [hw.volume_restrictClosed_density U e g he ht, hinv]

end IsPositiveForm

namespace IsKahlerRicciShrinker

variable [IsManifold I(n) ω X] [T3Space X] {φ : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- The form equation restricts to an open submanifold. -/
theorem restrict_form_equation (hs : IsKahlerRicciShrinker w φ a) (U : Opens X) [hU : Nonempty U] :
    (positive_restrictClosed hs.positive U).ricci + ddC n U (primitiveOn U φ) =
      a • restrictClosed w U := by
  apply closedForm_ext
  intro e z hz
  obtain ⟨x, he⟩ := Opens.chart_eq hU e.property
  let g := achart V(n) x.val
  change e.val = g.val.subtypeRestr hU at he
  have hg : z ∈ g.val.target :=
    g.val.subtypeRestr_target_subset hU (by rwa [← he])
  have hφ : primitiveOn U φ ∘ e.val.symm =ᶠ[𝓝 z] φ ∘ g.val.symm := by
    filter_upwards [e.val.open_target.eventually_mem hz] with t ht
    change φ (e.val.symm t).val = φ (g.val.symm t)
    rw [he] at ht ⊢
    exact congrArg φ (g.val.subtypeRestr_symm_apply hU ht)
  have hdd := (ddC_apply (primitiveOn U φ) e hz).trans <|
    (localDDC_congr hφ).trans (ddC_apply φ g hg).symm
  change (positive_restrictClosed hs.positive U).ricci.val e z +
      (ddC n U (primitiveOn U φ)).val e z = a • (restrictClosed w U).val e z
  rw [hs.positive.ricci_restrictClosed_chart U e g he hz, hdd, restrictClosed_chart w e g he hz]
  exact congrArg (fun b : ↥(closedForms n X) ↦ b.val g z) hs.equation

variable {m d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace V(m) Y]

/-- The induced auxiliary form on the fiber of an open submersion is
positive by the pullback pairing with the restricted ambient form. -/
theorem openFiberMetric_positive (hs : IsKahlerRicciShrinker w φ a) (U : Opens X) [Nonempty U]
    {q : U → Y} {y : Y} {P : V(n) ≃L[ℂ] (V(m) × V(d))}
    [ChartedSpace V(d) {x // q x = y}] [IsManifold I(d) ω {x // q x = y}]
    (A : Chart d {x // q x = y} → OpenPartialHomeomorph U V(n))
    (hA : ∀ e, IsFiberSlice q y P (A e) e.val) :
    IsPositiveForm (fiberMetric (positive_restrictClosed hs.positive U).volume A hA (primitiveOn U φ) a) :=
  fiberMetric_positive (positive_restrictClosed hs.positive U).volume A hA (primitiveOn U φ)
    hs.scale_pos.ne' (restrictClosed w U) (hs.restrict_form_equation U)
    (positive_restrictClosed hs.positive U)

end IsKahlerRicciShrinker
end LeanGeometry.Kahler
