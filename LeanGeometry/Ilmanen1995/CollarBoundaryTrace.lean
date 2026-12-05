module

public import LeanGeometry.Ilmanen1995.PeriodicPolygonBandPairing
public import LeanGeometry.Ilmanen1995.CollarOuterJordanRegion
import Mathlib.Tactic.Linarith

/-! # The actual outer arcs of the oriented refined collar -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "Circle₁" => AddCircle (1 : ℝ)
local notation "I" => Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The outer side of the positively corrected upper triangle is the
zero section at the actual lifted angular coordinate of the chord.
Without a parameter exchange this outer side runs in decreasing angle. -/
public theorem orientedPeriodicCollar_outer_side_readout
    (o : V ≃L[ℝ] Plane) (e : OpenPartialHomeomorph V (Circle₁ × ℝ))
    (p q : V) (θ : ℝ → ℝ)
    (hθ : ∀ t ∈ I, ((θ t : ℝ) : Circle₁) = (e (lineMap p q t)).1) :
    let z (a : ℝ) := e.symm ((a : Circle₁),0)
    let G := orientPeriodicCollarChart o e (periodicCollarBandFace e p q true)
    let j := (periodicCollarOrientationSidePerm o e).symm 0
    let φ (t : ℝ) := θ (1-periodicCollarOrientationSideParameter o e t)
    EqOn (G ∘ coordinateTriangleEdge j) (z ∘ φ) I := by
  intro z G j φ t ht
  have hParam : periodicCollarOrientationSideParameter o e t ∈ I := by
    unfold periodicCollarOrientationSideParameter
    split
    · exact ht
    · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hT : 1-periodicCollarOrientationSideParameter o e t ∈ I :=
    ⟨sub_nonneg.mpr hParam.2,sub_le_self _ hParam.1⟩
  let s := periodicCollarOrientationSideParameter o e t
  have hFlip : radialWedgeFlip (s,0) = (1-s,1) := by simp [radialWedgeFlip]
  change orientPeriodicCollarChart o e (periodicCollarBandFace e p q true)
    (coordinateTriangleEdge j t) = z (θ (1-s))
  rw [orientPeriodicCollarChart_side_readout,show periodicCollarOrientationSidePerm o e j = 0 from
    (periodicCollarOrientationSidePerm o e).apply_symm_apply 0]
  change periodicCollarChordBand e p q (radialWedgeFlip (s,0)) = z (θ (1-s))
  rw [hFlip]
  simp only [periodicCollarChordBand, sub_self, zero_mul, z, hθ (1-s) hT]

/-- The angular endpoints of each physical refined chord subdivide
exactly its original angular interval. The depth and the possibly
nonuniform affine refinement enter through the true angular lift. -/
public theorem periodicCollar_refined_outer_angle_nodes
    (o : V ≃L[ℝ] Plane) (e : OpenPartialHomeomorph V (Circle₁ × ℝ))
    (p q : V) {n : ℕ} (f : Fin (n+1) → ℝ)
    (hf : StrictMono f) (hf₀ : f 0 = 0) (hf₁ : f (Fin.last n) = 1)
    (θ : V → ℝ) (hθCont : ContinuousOn (θ ∘ lineMap p q) I)
    (hθMono : StrictMonoOn (θ ∘ lineMap p q) I)
    (hLift : ∀ t ∈ I, ((θ (lineMap p q t) : ℝ) : Circle₁) = (e (lineMap p q t)).1) :
    let L : ℝ →ᵃ[ℝ] V := lineMap p q
    let a (i : Fin (n+1)) := θ (L (f i))
    let u (i : Fin n) := L (f i.castSucc)
    let v (i : Fin n) := L (f i.succ)
    let J := orientedPlaneJacobian o (fun v : Plane ↦ e.symm ((v.1 : Circle₁),v.2)) 0
    let z (s : ℝ) := e.symm ((s : Circle₁),0)
    let phase (i : Fin n) (t : ℝ) :=
      θ (lineMap (u i) (v i) (1-periodicCollarOrientationSideParameter o e t))
    let edge (i : Fin n) :=
      orientPeriodicCollarChart o e (periodicCollarBandFace e (u i) (v i) true) ∘
        coordinateTriangleEdge ((periodicCollarOrientationSidePerm o e).symm 0)
    StrictMono a ∧ a 0 = θ p ∧ a (Fin.last n) = θ q ∧
    ∀ i, EqOn (edge i) (z ∘ phase i) I ∧ ContinuousOn (phase i) I ∧
      (if 0 < J then
        StrictAntiOn (phase i) I ∧ phase i 0 = a i.succ ∧ phase i 1 = a i.castSucc
      else
        StrictMonoOn (phase i) I ∧ phase i 0 = a i.castSucc ∧ phase i 1 = a i.succ) := by
  intro L a u v J z phase edge
  have hfI (i : Fin (n+1)) : f i ∈ I :=
    ⟨hf₀ ▸ hf.monotone (Fin.zero_le i), hf₁ ▸ hf.monotone (Fin.le_last i)⟩
  have hFrac (i : Fin n) : StrictMono (lineMap (f i.castSucc) (f i.succ) : ℝ →ᵃ[ℝ] ℝ) := by
    intro x y hxy
    rw [lineMap_apply_module', lineMap_apply_module']
    dsimp
    exact add_lt_add_left (mul_lt_mul_of_pos_right hxy (sub_pos.mpr (hf i.castSucc_lt_succ))) _
  have hParam (i : Fin n) : MapsTo (lineMap (f i.castSucc) (f i.succ)) I I := by
    intro t ht
    have h0 := (hFrac i).monotone ht.1
    have h1 := (hFrac i).monotone ht.2
    rw [lineMap_apply_zero] at h0
    rw [lineMap_apply_one] at h1
    exact ⟨(hfI _).1.trans h0,h1.trans (hfI _).2⟩
  have hLine (i : Fin n) (t : ℝ) :
      lineMap (u i) (v i) t = L (lineMap (f i.castSucc) (f i.succ) t) := by
    exact (L.apply_lineMap _ _ t).symm
  refine ⟨fun i j hij ↦ hθMono (hfI i) (hfI j) (hf hij),
    by simp [a,L,hf₀],by simp [a,L,hf₁],fun i ↦ ?_⟩
  let η (t : ℝ) := θ (lineMap (u i) (v i) t)
  have hRead : EqOn (edge i) (z ∘ phase i) I :=
    orientedPeriodicCollar_outer_side_readout o e (u i) (v i) η
      (fun t ht ↦ by simpa only [η,hLine] using hLift _ (hParam i ht))
  have hEq : η = (θ ∘ L) ∘ lineMap (f i.castSucc) (f i.succ) :=
    funext fun t ↦ congrArg θ (hLine i t)
  have hC : ContinuousOn η I := by
    rw [hEq]
    have hCL : Continuous (lineMap (f i.castSucc) (f i.succ) : ℝ →ᵃ[ℝ] ℝ) :=
      lineMap_continuous
    exact hθCont.comp hCL.continuousOn (hParam i)
  have hM : StrictMonoOn η I := by
    rw [hEq]
    exact hθMono.comp ((hFrac i).strictMonoOn I) (hParam i)
  have hη₀ : η 0 = a i.castSucc := by simp [η,u,a]
  have hη₁ : η 1 = a i.succ := by simp [η,v,a]
  refine ⟨hRead, ?_⟩
  change ContinuousOn (fun t ↦ η (1-periodicCollarOrientationSideParameter o e t)) I ∧ _
  by_cases hJ : 0 < J
  · have hP : (periodicCollarOrientationSideParameter o e) = _root_.id := by
      funext t
      unfold periodicCollarOrientationSideParameter
      exact ite_eq_left hJ
    dsimp only [phase]
    rw [hP, ite_eq_left hJ]
    have hMaps : MapsTo (fun t : ℝ ↦ 1-t) I I := fun _ ht ↦
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    exact ⟨hC.comp (continuous_const.sub continuous_id).continuousOn hMaps,
      fun x hx y hy hxy ↦ hM (hMaps hy) (hMaps hx) (sub_lt_sub_left hxy _),
      by simpa only [id_eq,sub_zero] using hη₁,
      by simpa only [id_eq,sub_self] using hη₀⟩
  · have hP : (periodicCollarOrientationSideParameter o e) = (fun t ↦ 1-t) := by
      funext t
      unfold periodicCollarOrientationSideParameter
      exact ite_eq_right hJ
    simpa only [phase,hP,sub_sub_cancel,ite_eq_right hJ] using
      ⟨hC,hM,hη₀,hη₁⟩

end LeanGeometry.Ilmanen1995
