module

public import LeanGeometry.Huisken1990.MaterialDensity
import Mathlib.Topology.ContinuousOn
namespace LeanGeometry.Huisken1990.MaterialCoordinates
open Set Filter Function Topology
open scoped Topology ContDiff InnerProductSpace
variable {m n : ℕ} {P E : Type*} [TopologicalSpace P] [MeasurableSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "X" => Fin n → ℝ
local notation "e" => fun i : Fin n ↦ Pi.single i (1 : ℝ)

/-- Joint continuity of the actual chart differential gives continuity of the
induced area ratio on any time set, including one-sided time intervals. -/
public theorem areaRatio_continuousOn_of_joint_spatial_fderiv (C : MaterialCoordinates m n P)
    (S : Set ℝ) (ho : ∀ i, IsOpenEmbedding (C.chart i)) (F : ℝ × P → E) (R : P → E)
    (hF : ∀ t ∈ S, ∀ i, ContDiff ℝ 1 ((fun p ↦ F (t,p)) ∘ C.chart i))
    (hFD : ∀ i, ContinuousOn (fun z : ℝ × X ↦
      fderiv ℝ ((fun p ↦ F (z.1,p)) ∘ C.chart i) z.2) (S ×ˢ univ))
    (hR : ∀ i, ContDiff ℝ 1 (R ∘ C.chart i))
    (hRi : ∀ i x, Injective (fderiv ℝ (R ∘ C.chart i) x)) :
    ContinuousOn (fun z : ℝ × P ↦ C.areaRatio (fun p ↦ F (z.1,p)) R z.2) (S ×ˢ univ) := by
  rintro ⟨t,p⟩ ⟨ht,_⟩
  obtain ⟨i,x,rfl⟩ := C.cover p
  let D := fun z : ℝ × P ↦ C.areaRatio (fun p ↦ F (z.1,p)) R z.2
  let G := fun z : ℝ × X ↦ Matrix.gram ℝ (fun j : Fin n ↦
    fderiv ℝ ((fun p ↦ F (z.1,p)) ∘ C.chart i) z.2 (Pi.single j (1 : ℝ)))
  have hG : ContinuousOn G (S ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro a
    apply continuousOn_pi.mpr
    intro b
    exact ((hFD i).clm_apply continuousOn_const).inner ((hFD i).clm_apply continuousOn_const)
  have hden : ContinuousOn (fun z : ℝ × X ↦ C.density R i z.2) (S ×ˢ univ) :=
    ((C.density_cont R hR i).comp continuous_snd).continuousOn
  have hnum : ContinuousOn (fun z : ℝ × X ↦ Real.sqrt (G z).det) (S ×ˢ univ) :=
    Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn hG)
  have hquot : ContinuousOn (fun z : ℝ × X ↦ Real.sqrt (G z).det / C.density R i z.2) (S ×ˢ univ) :=
    hnum.div hden (fun z _ ↦ (C.density_pos_of_injective R i z.2 (hRi i z.2)).ne')
  let emb := fun z : ℝ × X ↦ (z.1, C.chart i z.2)
  have hemb : IsOpenEmbedding emb := IsOpenEmbedding.id.prodMap (ho i)
  have hOn : ContinuousWithinAt (D ∘ emb) (S ×ˢ univ) (t,x) := by
    apply (hquot (t,x) ⟨ht,trivial⟩).congr
    · intro z hz
      change C.areaRatio (fun p ↦ F (z.1,p)) R (C.chart i z.2) = _
      rw [C.areaRatio_chart _ _ (hF z.1 hz.1) hR
        (fun j w ↦ C.density_pos_of_injective R j w (hRi j w))]
      rfl
    · change C.areaRatio (fun p ↦ F (t,p)) R (C.chart i x) = _
      rw [C.areaRatio_chart _ _ (hF t ht) hR
        (fun j w ↦ C.density_pos_of_injective R j w (hRi j w))]
      rfl
  change Tendsto D (𝓝[S ×ˢ univ] (t,C.chart i x)) (𝓝 (D (t,C.chart i x)))
  rw [← hemb.map_nhdsWithin_preimage_eq (S ×ˢ univ) (t,x)]
  change Tendsto (D ∘ emb) (𝓝[emb ⁻¹' (S ×ˢ univ)] (t,x)) (𝓝 (D (emb (t,x))))
  exact hOn
end LeanGeometry.Huisken1990.MaterialCoordinates
