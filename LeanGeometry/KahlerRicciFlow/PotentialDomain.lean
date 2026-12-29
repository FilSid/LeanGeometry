module

public import LeanGeometry.KahlerRicciFlow.TimeGraph
public import LeanGeometry.KahlerRicciFlow.MetricLinearization
public import LeanGeometry.KahlerRicciFlow.HeatChart
public import LeanGeometry.KahlerRicciFlow.AtlasRegularity
import LeanGeometry.Analysis.PDE.UniformSpatialJets
import Mathlib.Topology.Order.ProjIcc

/-!
# A graph domain for variations with zero initial trace

Use open subcharts U for the first and second spatial derivatives. The
compact sets K on which the forcing and the Levi entries are measured
lie inside U. This avoids assigning independent jets on the boundary.
-/

public section
namespace KAWA
open Set Filter LeanGeometry Matrix
open scoped Topology Manifold ContDiff BoundedContinuousFunction ENNReal Matrix.Norms.Elementwise
noncomputable section

local notation "J" => Icc (0 : ℝ) 1
local notation "clip" => (projIcc (0 : ℝ) 1 zero_le_one)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "D₁" => (V →L[ℝ] ℝ)
local notation "D₂" => (V →L[ℝ] D₁)
local notation "W" => ((X × ↥J) →ᵇ ℝ)
variable (s : Finset X) (e : X → Chart n X) (K U : X → Set (Fin n → ℂ)) (α : ℝ)
local notation "G" => (chartForcing s e K α)
/-- The time and space points used for uniform convergence on open subcharts. -/
abbrev JetPoints := Σ i : ↥s, ↥J × ↥(U i)
local notation "Q" => JetPoints s U
local notation "P" => ChartPoints s K
local notation "H" => (chartPieces s K α)

/-- Bounded continuous derivative fields with their norm topology. -/
abbrev JetField (F : Type*) [NormedAddCommGroup F] := Q →ᵇ F

/-- Values, time derivative, spatial first and second derivatives and
real and imaginary parts of the complex Hessian. -/
abbrev PotentialData :=
  W × ↥G × (JetField s U D₁) × (JetField s U D₂) × (Fin n → Fin n → ↥H × ↥H)

variable {s e K U α}
local notation "Y" => PotentialData s e K U α

/-- Extend a derivative field by zero outside its open subchart.
All subsequent differentiations are at interior points. -/
@[expose] def jetSlice {A : Type*} [NormedAddCommGroup A]
    (v : Q →ᵇ A) (i : ↥s) (t : ↥J) (z : V) : A := by
  classical
  exact if h : z ∈ U i then v ⟨i,t,⟨z,h⟩⟩ else 0

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem jetSlice_mem {A : Type*} [NormedAddCommGroup A]
    (v : Q →ᵇ A) (i : ↥s) (t : ↥J) (z : V) (h : z ∈ U i) :
    jetSlice v i t z = v ⟨i,t,⟨z,h⟩⟩ := by simp [jetSlice,h]

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem jetSlice_cont {A : Type*} [NormedAddCommGroup A]
    (v : Q →ᵇ A) (i : ↥s) (t : ↥J) :
    ContinuousOn (jetSlice v i t) (U i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (U i).domRestrict (jetSlice v i t) = fun z ↦ v ⟨i,t,z⟩ :=
    funext fun z ↦ jetSlice_mem v i t z z.property
  rw [h]
  exact v.continuous.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))

omit [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X] in
private theorem jetSlice_lim {A : Type*} [NormedAddCommGroup A]
    {v : ℕ → Q →ᵇ A} {w : Q →ᵇ A} (hv : Tendsto v atTop (𝓝 w)) (i : ↥s) (t : ↥J) :
    TendstoUniformlyOn (fun k ↦ jetSlice (v k) i t) (jetSlice w i t) atTop (U i) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with k hk z hz
  rw [jetSlice_mem _ _ _ _ hz,jetSlice_mem _ _ _ _ hz,dist_comm]
  rw [dist_eq_norm] at hk ⊢
  exact lt_of_le_of_lt ((v k - w).norm_coe_le_norm _) hk

private theorem levi_add (a b : D₂) : leviMatrix (a + b) = leviMatrix a + leviMatrix b := by
  ext i j; apply Complex.ext <;> simp [leviMatrix,leviValue] <;> ring

private theorem levi_smul (r : ℝ) (a : D₂) : leviMatrix (r • a) = r • leviMatrix a := by
  ext i j; apply Complex.ext <;> simp [leviMatrix,leviValue] <;> ring

local notation "A₁(" u ")" => (Prod.fst (Prod.snd (Prod.snd u)))
local notation "A₂(" u ")" => (Prod.fst (Prod.snd (Prod.snd (Prod.snd u))))
local notation "B(" u ")" => (Prod.snd (Prod.snd (Prod.snd (Prod.snd u))))

variable (s e K U α)

set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000

/-- Closed graph with zero initial trace. The two spatial fields record
actual real derivatives, and the weighted fields are their Levi entries. -/
@[expose] def potentialDomain : Submodule ℝ Y where
  carrier := {u |
    (∀ x, u.1 (x,clip 0) = 0 ∧ ∀ t : ↥J,
      HasDerivWithinAt (fun r ↦ u.1 (x,clip r)) (u.2.1.val.1 (x,t)) J t.val) ∧
    (∀ (i : ↥s) (t : ↥J) z, z ∈ U i →
      HasFDerivAt (fun y ↦ u.1 ((e i).val.symm y,t)) (jetSlice A₁(u) i t z) z ∧
      HasFDerivAt (jetSlice A₁(u) i t) (jetSlice A₂(u) i t z) z) ∧
    ∀ (p : P) i j,
      let a := jetSlice A₂(u) p.1 ⟨p.2.val.1,p.2.property.1⟩ p.2.val.2
      (B(u) i j).1.val.1 p = (leviMatrix a i j).re ∧
      (B(u) i j).2.val.1 p = (leviMatrix a i j).im}
  zero_mem' := by
    refine ⟨fun x ↦ ⟨rfl,fun t ↦ ?_⟩,fun i t z _ ↦ ?_,fun p i j ↦ ?_⟩
    · exact hasDerivWithinAt_const _ _ _
    · have h {A : Type} [NormedAddCommGroup A] : jetSlice (0 : Q →ᵇ A) i t = 0 := by
        ext y
        simp [jetSlice]
      change HasFDerivAt (fun _ : V ↦ (0 : ℝ)) (jetSlice (0 : JetField s U D₁) i t z) z ∧
        HasFDerivAt (jetSlice (0 : JetField s U D₁) i t) (jetSlice (0 : JetField s U D₂) i t z) z
      rw [h (A := D₁),h (A := D₂)]
      exact ⟨hasFDerivAt_const _ _,hasFDerivAt_const _ _⟩
    · have h : ∀ (i : ↥s) t z, jetSlice (0 : JetField s U D₂) i t z = 0 := by
        intros
        simp [jetSlice]
      change 0 = (leviMatrix (jetSlice (0 : JetField s U D₂) p.1 ⟨p.2.val.1,p.2.property.1⟩
        p.2.val.2) i j).re ∧ 0 = (leviMatrix (jetSlice (0 : JetField s U D₂) p.1
          ⟨p.2.val.1,p.2.property.1⟩ p.2.val.2) i j).im
      simp [h,leviMatrix,leviValue]
  add_mem' := by
    intro u v hu hv
    have h {A : Type} [NormedAddCommGroup A] (a b : Q →ᵇ A) (i : ↥s) (t : ↥J) :
        jetSlice (a+b) i t = jetSlice a i t + jetSlice b i t := by
      funext z
      by_cases hz : z ∈ U i <;> simp [jetSlice,hz]
    refine ⟨fun x ↦ ⟨?_,fun t ↦ ((hu.1 x).2 t).add ((hv.1 x).2 t)⟩,
      fun i t z hz ↦ ?_, fun p i j ↦ ?_⟩
    · exact (congrArg₂ (· + ·) (hu.1 x).1 (hv.1 x).1).trans (zero_add 0)
    · simp only [Prod.fst_add,Prod.snd_add,h (A := D₁),h (A := D₂),Pi.add_apply]
      exact ⟨(hu.2.1 i t z hz).1.add (hv.2.1 i t z hz).1,
        (hu.2.1 i t z hz).2.add (hv.2.1 i t z hz).2⟩
    · simp only [Prod.fst_add,Prod.snd_add,h (A := D₂),Pi.add_apply,levi_add,Matrix.add_apply,
        Complex.add_re,Complex.add_im]
      exact ⟨congrArg₂ (· + ·) (hu.2.2 p i j).1 (hv.2.2 p i j).1,
        congrArg₂ (· + ·) (hu.2.2 p i j).2 (hv.2.2 p i j).2⟩
  smul_mem' := by
    intro r u hu
    have h {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
        (a : Q →ᵇ A) (i : ↥s) (t : ↥J) :
        jetSlice (r • a) i t = r • jetSlice a i t := by
      funext z
      by_cases hz : z ∈ U i <;> simp [jetSlice,hz]
    refine ⟨fun x ↦ ⟨?_,fun t ↦ ((hu.1 x).2 t).const_smul r⟩,
      fun i t z hz ↦ ?_, fun p i j ↦ ?_⟩
    · exact (congrArg (r • ·) (hu.1 x).1).trans (smul_zero _)
    · simp only [Prod.smul_fst,Prod.smul_snd,h (A := D₁),h (A := D₂),Pi.smul_apply]
      exact ⟨(hu.2.1 i t z hz).1.const_smul r,(hu.2.1 i t z hz).2.const_smul r⟩
    · simp only [Prod.smul_fst,Prod.smul_snd,h (A := D₂),Pi.smul_apply,levi_smul,Matrix.smul_apply,
        Complex.smul_re,Complex.smul_im]
      exact ⟨congrArg (r • ·) (hu.2.2 p i j).1,congrArg (r • ·) (hu.2.2 p i j).2⟩

variable {s e K U α}

instance chartPieces_completeSpace : CompleteSpace ↥(chartPieces s K α) := by
  unfold chartPieces
  infer_instance

private theorem levi_lim {a : ℕ → D₂} {b : D₂} (ha : Tendsto a atTop (𝓝 b))
    (i j : Fin n) :
    Tendsto (fun k ↦ leviMatrix (a k) i j) atTop (𝓝 (leviMatrix b i j)) := by
  have hc : Continuous (fun r : D₂ ↦ leviMatrix r i j) := by
    simp only [leviMatrix,of_apply,leviValue]
    have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp_rw [he]
    fun_prop
  exact hc.continuousAt.tendsto.comp ha

private theorem graph_lim {P₀ Q₀ : Type*} {a b : Q₀ → P₀} {d : Q₀ → ℝ}
    {f : ℕ → ↥(holderGraph a b d)} {g : ↥(holderGraph a b d)}
    (hf : Tendsto f atTop (𝓝 g)) (p : P₀) :
    Tendsto (fun k ↦ (f k).val.1 p) atTop (𝓝 (g.val.1 p)) :=
  (lp.lipschitzWith_one_eval ∞ p).continuous.continuousAt.tendsto.comp
    (continuousAt_subtype_val.tendsto.comp hf).fst_nhds

/-- Closedness on the entire cylinder, including time zero. No estimate
for the inverse of the heat operator is used in this argument. -/
theorem potentialDomain_complete
    (hc : ∀ x, ∃ i ∈ s, x ∈ (e i).val.source ∧ (e i).val x ∈ interior (K i))
    (hα : 0 < α) (ho : ∀ i, IsOpen (U i)) (hk : ∀ i, K i ⊆ U i) :
    CompleteSpace ↥(potentialDomain s e K U α) := by
  suffices hclosed : IsClosed (potentialDomain s e K U α : Set Y) from
    hclosed.completeSpace_coe
  apply IsSeqClosed.isClosed
  intro v u hv hu
  have h1 := hu.fst_nhds
  have h2 := hu.snd_nhds.fst_nhds
  have h3 := hu.snd_nhds.snd_nhds.fst_nhds
  have h4 := hu.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have h5 := hu.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  refine ⟨tendsto_chartForcing_deriv hc hα h1 h2 (fun k ↦ (hv k).1),?_,?_⟩
  · intro i t z hz
    apply And.right (a := ContDiffAt ℝ 2 (fun y ↦ u.1 ((e i).val.symm y,t)) z)
    exact spatialJets_of_tendstoUniformlyOn (ho i)
      (fun k y hy ↦ ((hv k).2.1 i t y hy).1)
      (fun k y hy ↦ ((hv k).2.1 i t y hy).2)
      (fun k ↦ jetSlice_cont A₂(v k) i t)
      (fun y _ ↦ (BoundedContinuousFunction.evalCLM ℝ ((e i).val.symm y,t)).continuous.continuousAt.tendsto.comp h1)
      (jetSlice_lim h3 i t) (jetSlice_lim h4 i t) z hz
  · intro p i j
    let t : ↥J := ⟨p.2.val.1,p.2.property.1⟩
    have h := levi_lim ((jetSlice_lim h4 p.1 t).tendsto_at (hk p.1 p.2.property.2)) i j
    have hb := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h5 i) j)
    refine ⟨tendsto_nhds_unique (graph_lim hb.fst_nhds p) ?_,
      tendsto_nhds_unique (graph_lim hb.snd_nhds p) ?_⟩
    · exact (Complex.continuous_re.continuousAt.tendsto.comp h).congr
        (fun k ↦ ((hv k).2.2 p i j).1.symm)
    · exact (Complex.continuous_im.continuousAt.tendsto.comp h).congr
        (fun k ↦ ((hv k).2.2 p i j).2.symm)

end
end KAWA
