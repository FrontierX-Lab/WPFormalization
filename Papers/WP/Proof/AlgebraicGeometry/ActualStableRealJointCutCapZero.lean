import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapDerivative

/-! Opening a pair at cap size zero recovers the original higher-dimensional integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open AtlasUnion

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

private theorem test_power (I : A →ₗ[ℝ] ℝ) (J : B →ₗ[ℝ] ℝ)
    (k : A) (p : Fin n → A) (m : B) (q : Fin n → B)
    (ht : ∀ (T : Test n), Natural T → I (T A k p) = J (T B m q))
    (r : ℝ) (s : Fin n → ℝ) (d : ℕ) (T : Test n) (hT : Natural T) :
    I ((r • k + ∑ j, s j • p j) ^ d * T A k p) =
      J ((r • m + ∑ j, s j • q j) ^ d * T B m q) := by
  induction d generalizing T with
  | zero => simpa only [pow_zero, one_mul] using ht T hT
  | succ d ih =>
    have hs : ∀ j, I ((r • k + ∑ t, s t • p t) ^ d * (p j * T A k p)) =
        J ((r • m + ∑ t, s t • q t) ^ d * (q j * T B m q)) := by
      intro j
      exact ih (fun C _ l x => x j * T C l x) (by
        intro C D _ _ f t x
        rw [map_mul, hT f t x])
    have hk : I ((r • k + ∑ j, s j • p j) ^ d * (k * T A k p)) =
        J ((r • m + ∑ j, s j • q j) ^ d * (m * T B m q)) :=
      ih (fun C _ l x => l * T C l x) (by
        intro C D _ _ f t x
        rw [map_mul, hT f t x])
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc _ _ (T B m q)]
    simp only [add_mul, Finset.sum_mul, smul_mul_assoc, mul_add, Finset.mul_sum,
      mul_smul_comm, map_add, map_sum, map_smul, hk, hs]

private theorem transfer_power (I : A →ₗ[ℝ] ℝ) (J : B →ₗ[ℝ] ℝ)
    (k : A) (p : Fin n → A) (m : B) (q : Fin n → B)
    (ht : ∀ (T : Test n), Natural T → I (T A k p) = J (T B m q))
    (r : ℝ) (s : Fin n → ℝ) (d : ℕ) :
    I ((r • k + ∑ j, s j • p j) ^ d) =
      J ((r • m + ∑ j, s j • q j) ^ d) := by
  simpa only [mul_one] using test_power I J k p m q ht r s d
    (fun _ _ _ _ => 1) (fun f _ _ => map_one f)

def openedLengths (i : Fin n) (L : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 0 (Function.update L i 0)

private theorem opened_class (i : Fin n) (L : Fin n → ℝ) (m : B) (q : Fin (n + 1) → B) :
    (2 * Real.pi ^ 2) • m + ∑ j, (openedLengths i L j ^ 2 / 2) • q j =
      pairAmbient i L m (fun j => q j.succ) := by
  rw [pairAmbient]
  congr 1
  rw [Fin.sum_univ_succ]
  simp only [openedLengths, Fin.cons_zero, Fin.cons_succ, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, zero_smul, zero_add]
  rw [← Finset.sum_erase_add _
    (fun j => (Function.update L i 0 j ^ 2 / 2) • q j.succ) (Finset.mem_univ i)]
  simp only [Function.update_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, zero_smul, add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
theorem cap_zero (i : Fin n) (L : Fin n → ℝ) :
    capVolume hr i L 0 = boundaryValue g (n + 1) (openedLengths i L) := by
  let h := stable_succ hr
  have ht := @transfer_power (n + 1) _ _ (ring h) (algebra h)
    (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra (actualIntegral h) IC
    (kappa₁ h) (marked h) (sourceLog hr).inEvenRing (fun j => (C₀ j).inEvenRing)
    (actual_pairing h S₀ (atlas h) V₀ (sourceLog hr) C₀)
    (2 * Real.pi ^ 2) (fun j => openedLengths i L j ^ 2 / 2) (WP.dimension g n + 1)
  rw [opened_class i L (sourceLog hr).inEvenRing] at ht
  rw [← boundary_integral h, capVolume, capClass, zero_smul, add_zero]
  refine (congrArg (· / ((WP.dimension g n + 1).factorial : ℝ)) ht.symm).trans ?_
  exact congrArg (fun d : ℕ => actualIntegral h (boundaryClass h (openedLengths i L) ^ d) /
    d.factorial) (Collision.dimension_succ hr).symm

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
