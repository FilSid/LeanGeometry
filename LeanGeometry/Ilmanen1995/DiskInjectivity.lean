module

public import LeanGeometry.Ilmanen1995.DiskOuterInjectivity
public import LeanGeometry.Ilmanen1995.DiskCoreProjection
import Mathlib.Tactic.Linarith

/-! # Injectivity on an entire component with a radial minimum

For Ilmanen (1995), Lemma 12. The minimum-centered barrier controls
the height down to the center. The projection argument applies on
the central disk and the winding gap propagates injectivity outward.
-/

namespace LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Function Set
open scoped ContDiff Manifold

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis" => Module.Basis.finTwoProd ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : EmbeddedShrinkerChartAtlas E) {R : ℝ}

/-- The ambient immersion is injective on the whole disk, including
levels arbitrarily far from the unique radial minimum. -/
public theorem injOn_of_disk_minimum (q : E) (V : Set A.manifold) (z : A.manifold)
    (hz : z ∈ V) (hpos : 0 < ‖A.immersion z - q‖)
    (hmin : ∀ x ∈ V, x ≠ z → ‖A.immersion z - q‖ < ‖A.immersion x - q‖)
    (ho : IsOpen V) (hconn : IsConnected V) (hr : ∀ x ∈ V, ‖A.immersion x - q‖ < R)
    (hc : ∀ c d : ℝ, 0 < c → d < R →
      IsCompact {x ∈ V | ‖A.immersion x - q‖ ∈ Icc c d})
    (hreg : ∀ x ∈ V, x ≠ z →
      letI : ChartedSpace ℂ A.manifold := atlasChartedSpaceComplex A
      mfderiv IC IR (atlasRadialSq A q) x ≠ 0)
    (hcurv : ∀ x ∈ V, let i := A.chosenIdx x
      Real.sqrt (chartSecondFundamentalSq (A.G i) basis (A.sheetChart i x)) *
        ‖A.immersion x - q‖ ≤ 1/1000000) :
    InjOn A.immersion V := by
  have hlo (x) (hx : x ∈ V) : ‖A.immersion z - q‖ ≤ ‖A.immersion x - q‖ := by
    rcases eq_or_ne x z with rfl | h
    · exact le_rfl
    · exact (hmin x hx h).le
  have hproper (y) (hy : y ∈ V) (a) (ha : 0 < a) :
      IsCompact {x ∈ V | ‖A.immersion x - q‖ ∈ Icc a ‖A.immersion y - q‖} :=
    hc _ _ ha (hr y hy)
  have hb := A.normalHeight_le_from_minimum (q := q) (η := 1/1000000) (by norm_num)
    hpos.le hlo ho hproper (fun x hx h ↦ hreg x hx (fun he ↦ by subst x; exact h.ne rfl)) hcurv
  obtain ⟨P,hP,⟨e⟩⟩ := A.exists_sliceProjection z
  obtain ⟨hj,ht⟩ := A.disk_core_projection q V z hz hpos hmin ho hproper
    (fun x hx ↦ by linarith only [hlo x hx,hb x hx]) hcurv P hP
  exact A.injOn_of_disk_core ho hconn hz hpos rfl hr hmin
    (fun c d hl ↦ hc c d (hpos.trans hl))
    (fun x hx ↦ by linarith only [hlo x hx,hb x hx]) hcurv P e hj (fun x hx h ↦ ht x ⟨hx,h⟩)

end LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas
