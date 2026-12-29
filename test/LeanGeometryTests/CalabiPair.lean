module

import LeanGeometry.KahlerRicciFlow.CalabiPair
import Mathlib.Util.AssertNoSorry

namespace KAWA
open Matrix
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Fin n → Fin n → ℂ)

assert_no_sorry KAWA.calabiPair
assert_no_sorry KAWA.calabiPair_apply
assert_no_sorry KAWA.calabiPair_self
assert_no_sorry KAWA.contDiffAt_calabiPair

noncomputable example (G : Mat) : Tns →L[ℝ] Tns →L[ℝ] ℝ := calabiPair G
example (G : Mat) (A B : Fin n → Mat) : calabiPair G A B =
    (∑ k, ∑ l, G⁻¹ k l * (G⁻¹ * ((A l)ᴴ * G⁻¹ * B k)).trace).re :=
  calabiPair_apply G A B

example (G : Mat) (A : Tns) : calabiPair G A A = (traceTensorSquare G G A).re :=
  calabiPair_self G A

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000

example {G : Mat} (hp : G.PosDef) : ContDiffAt ℝ ∞ (calabiPair (n := n)) G :=
  contDiffAt_calabiPair hp

example {G : Mat} (hp : G.PosDef) (A B : Tns) :
    ContDiffAt ℝ 2 (fun m ↦ calabiPair m A B) G :=
  (((contDiffAt_calabiPair hp).clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le
    (by simp)

end KAWA
