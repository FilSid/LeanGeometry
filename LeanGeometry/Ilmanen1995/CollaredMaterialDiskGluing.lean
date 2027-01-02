module

public import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskDouble
import LeanGeometry.Ilmanen1995.MaterialDiskGluing
import LeanGeometry.Ilmanen1995.SmoothRiemannianDiskCollar

/-! # Extending an exterior diffeomorphism over collared material disks

Apply smooth disk recognition to each region and glue using the prescribed
coordinates on the outer collars. The exterior map must identify both sides
of each overlap. This is the disk replacement step of Ilmanen (1995),
Theorem 1(iii), conditional on the material regions and exterior comparison.
-/

namespace LeanGeometry.Ilmanen1995.CollaredRegion

open Function Set TopologicalSpace TauCeti
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

/-- The open disk in real plane coordinates used by smooth disk recognition. -/
@[expose] public noncomputable def modelDisk : Opens Plane :=
  ⟨{p : Plane | ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4},
    isOpen_lt (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous) continuous_const⟩

public theorem mem_modelDisk_iff {p : Plane} :
    p ∈ modelDisk ↔ ‖Complex.equivRealProdCLM.symm p‖ < 9 / 4 := Iff.rfl

variable {ι M N : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]

/-- Extend the exterior comparison across disjoint collared regions with Euler
characteristic one. Each target chart takes values in the recognition disk.
The condition on target membership also checks the inverse overlap. -/
public theorem exists_diffeomorph_of_exterior
    (V : Opens M) (U : Opens N) (A : Opens M) (B : Opens N)
    (C : ι → CollaredRegion M) [∀ i, FiniteCWType ↥(C i).SigmaBar]
    (hχ : ∀ i, eulerChar ↥(C i).SigmaBar = 1)
    (T : ι → Opens N) (g : Diffeomorph IP J A B ∞)
    (k : ∀ i, Diffeomorph J IP (T i) modelDisk ∞)
    (hV : (V : Set M) = (A : Set M) ∪ ⋃ i, (C i).U)
    (hU : (U : Set N) = (B : Set N) ∪ ⋃ i, (T i : Set N))
    (hC : Pairwise (Disjoint on fun i ↦ (C i).U))
    (hT : Pairwise (Disjoint on fun i ↦ (T i : Set N)))
    (hoverlap : ∀ i (x : A), x.val ∈ (C i).U ↔ (g x).val ∈ T i)
    (hcollar : ∀ i (x : A) (hx : x.val ∈ (C i).U),
      ∃ w : ℂ, (2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4) ∧ (C i).ψ w = x.val ∧
        (k i ⟨(g x).val, (hoverlap i x).mp hx⟩).val = Complex.equivRealProdCLM w) :
    ∃ F : Diffeomorph IP J V U ∞,
      (∀ (x : V) (hx : x.val ∈ A), (F x).val = (g ⟨x.val, hx⟩).val) ∧
      (∀ (y : U) (hy : y.val ∈ B), (F.symm y).val = (g.symm ⟨y.val, hy⟩).val) ∧
      ∀ i, ∃ f : Diffeomorph IP J (C i).uOpen (T i) ∞,
        (∀ (x : V) (hx : x.val ∈ (C i).U), (F x).val = (f ⟨x.val, hx⟩).val) ∧
        (∀ (y : U) (hy : y.val ∈ T i), (F.symm y).val = (f.symm ⟨y.val, hy⟩).val) ∧
        ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
          (k i (f ⟨(C i).ψ w, (C i).hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩)).val =
            Complex.equivRealProdCLM w := by
  have hrec (i : ι) : ∃ Φ : Diffeomorph IP IP (C i).uOpen modelDisk ∞,
      ∀ (w : ℂ) (hw : 2 ≤ ‖w‖ ∧ ‖w‖ < 9 / 4),
        (Φ ⟨(C i).ψ w, (C i).hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩).val =
          Complex.equivRealProdCLM w :=
    (C i).exists_diffeomorph_ball_plane_agreeing_on_outerCollar (hχ i)
  choose Φ hΦ using hrec
  let f (i : ι) := (Φ i).trans (k i).symm
  have hmatch (i : ι) (x : A) (hx : x.val ∈ (C i).U) :
      (g x).val = (f i ⟨x.val, hx⟩).val := by
    obtain ⟨w, hw, heq, hk⟩ := hcollar i x hx
    have he : (⟨x.val, hx⟩ : (C i).uOpen) =
        ⟨(C i).ψ w, (C i).hψ_maps ⟨one_lt_two.trans_le hw.1, hw.2⟩⟩ :=
      Subtype.ext heq.symm
    have hcoord : k i ⟨(g x).val, (hoverlap i x).mp hx⟩ = Φ i ⟨x.val, hx⟩ := by
      rw [he]
      exact Subtype.ext (hk.trans (hΦ i w hw).symm)
    change (g x).val = ((k i).symm (Φ i ⟨x.val, hx⟩)).val
    rw [← hcoord, (k i).symm_apply_apply]
  have hpre (i : ι) (y : B) (hy : y.val ∈ T i) : (g.symm y).val ∈ (C i).U := by
    apply (hoverlap i (g.symm y)).mpr
    rwa [g.apply_symm_apply]
  obtain ⟨F, hA, hS, hB, hT'⟩ := exists_diffeomorph_of_disjoint_disks V U A B
    (fun i ↦ (C i).uOpen) T g f hV hU hC hT hmatch hpre
  refine ⟨F, hA, hB, fun i ↦ ⟨f i, hS i, hT' i, ?_⟩⟩
  intro w hw
  change (k i ((k i).symm (Φ i ⟨_, _⟩))).val = _
  rw [(k i).apply_symm_apply]
  exact hΦ i w hw

end LeanGeometry.Ilmanen1995.CollaredRegion
