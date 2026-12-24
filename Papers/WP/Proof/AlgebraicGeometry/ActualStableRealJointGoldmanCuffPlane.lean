import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMarkedTwistLift

/-! The signed two-form in a one-cuff chart is fixed by one nonzero twist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem skew_plane {d : ℕ} (hd : d = 1)
    (B : RealModel d → Module.Dual ℝ (RealModel d))
    (hs : ∀ v w, B v w = -B w v)
    {z : RealModel d} (hz : z ≠ 0) (ht : ∀ v, B v z = 0)
    (v w : RealModel d) : B v w = 0 := by
  subst d
  let b := Pi.basisFun ℝ (Fin 2)
  have he (u t : RealModel 1) : B u t = t 0 * B u (b 0) + t 1 * B u (b 1) := by
    have h := congrArg (B u) (b.sum_repr t)
    simp only [b, map_add, map_smul, smul_eq_mul, Pi.basisFun_repr, Fin.sum_univ_two] at h
    exact h.symm
  have hd (t : RealModel 1) : B t t = 0 := by linarith only [hs t t]
  have h₀ : B (b 0) (b 1) = 0 := by
    by_contra hn
    apply hz
    funext k
    change Fin 2 at k
    fin_cases k
    · have h := ht (b 1)
      rw [he, hd, hs (b 1) (b 0), mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr hn)
    have h := ht (b 0)
    rw [he, hd, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  have h₁ : B (b 1) (b 0) = 0 := (hs _ _).trans (by rw [h₀, neg_zero])
  rw [he, hs v (b 0), hs v (b 1), he (b 0), he (b 1), hd, hd, h₀, h₁]
  ring

def cuffFunctional (m : V → X₀) (x v : V) : Module.Dual ℝ V where
  toFun := cuffPairing F m x v
  map_add' w y := by
    simp only [cuffPairing, angleVelocity, dir, map_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' r w := by
    simp only [cuffPairing, angleVelocity, dir, map_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem cuff_skew (m : V → X₀) (x v w : V) :
    cuffPairing F m x v w = -cuffPairing F m x w v := by
  simp only [cuffPairing, ← Finset.sum_neg_distrib, neg_sub]

theorem cuff_twist (hm : DifferentiableAt ℝ (coords F ∘ m) x)
    {z : V} (hz : fderiv ℝ (coords F ∘ m) x z = twist j) (v : V) :
    cuffPairing F m x v z = fderiv ℝ (cuff D j ∘ m) x v := by
  have hl (k : Fin d₀) : fderiv ℝ (cuff D k ∘ m) x z = 0 := by
    rw [cuff_derivative F m k hm, hz, split_twist_left]
  have ht (k : Fin d₀) : angleVelocity F m x z k = if k = j then 1 else 0 := by
    let A : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d₀ (.inr k))
    have he : (fun y => raw F (m y) k) = A ∘ (coords F ∘ m) := by
      funext y
      change _ = (split g n (coords F (m y))).2 k
      rw [coords, MeasurableEquiv.apply_symm_apply]
      rfl
    rw [angleVelocity, dir, he, fderiv_comp x A.differentiableAt hm,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hz]
    exact split_twist_right g n j k
  simp only [cuffPairing, hl, ht, zero_mul, sub_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
