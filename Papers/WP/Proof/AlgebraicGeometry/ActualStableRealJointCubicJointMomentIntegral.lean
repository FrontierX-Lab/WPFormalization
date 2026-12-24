import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentPairs

/-! The actual all-cusp joint moments from the short labelled box masses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open Graft PairList Sweep Physical.Surgery Physical.Weak
open Cutting WP.Analysis.DifferentialPolynomials

variable {g n m : ℕ} (hg : 3 ≤ g) (hn : 0 < n)
local notation "S₀" => root hg (n + m)

include hn in
theorem joint_moment_integral (p : Fin m ↪ Fin n) (A : Pairs (S₀) m)
    (k : Fin m → ℕ) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    (hl : ∀ i, Real.sqrt (6 * s i) ≤ 1 / 2)
    (hb : ∀ i, Real.sqrt (6 * s i) ≤ ShortExit.bound) :
    (Integrable (fun x => ∏ i, iteratedDeriv (k i + 1) (rise (s i))
      (pairMoment (A (i,false)).val (A (i,true)).val x)) (S₀).ν) ∧
    (IntegrableOn (fun z => boxIntegral (labelMass g n)
      (List.ofFn fun i => (p i, Real.sqrt (2 * z i))) 0 * momentKernel k s z) (momentBox s)) ∧
    (∫ x, ∏ i, iteratedDeriv (k i + 1) (rise (s i))
      (pairMoment (A (i,false)).val (A (i,true)).val x) ∂(S₀).ν) =
    ∫ z in momentBox s, boxIntegral (labelMass g n)
      (List.ofFn fun i => (p i, Real.sqrt (2 * z i))) 0 * momentKernel k s z := by
  let M (i : Fin m) (x : (S₀).Q) := pairMoment (A (i,false)).val (A (i,true)).val x
  let : IsFiniteMeasure (S₀).ν := ⟨by
    rw [measure_volume]
    exact (actualWPModuliMeasure_finite _ _ _ (S₀).hs (S₀).hp).lt_top⟩
  obtain ⟨hi,hj,he⟩ := joint_distribution (S₀).ν M (fun _ => measurable_pairMoment _ _)
    (fun _ x => (pairMoment_bounds _ _ x).1) k hs
  have heq : (fun z => ((S₀).ν {x | ∀ i, M i x < z i}).toReal * momentKernel k s z)
      =ᵐ[volume.restrict (momentBox s)] fun z => boxIntegral (labelMass g n)
        (List.ofFn fun i => (p i, Real.sqrt (2 * z i))) 0 * momentKernel k s z := by
    have hm : MeasurableSet (momentBox s) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    filter_upwards [ae_restrict_mem hm] with z hz
    have hu (i : Fin m) : Real.sqrt (2 * z i) ≤ Real.sqrt (6 * s i) :=
      Real.sqrt_le_sqrt (by linarith only [(hz i (mem_univ i)).2])
    exact congrArg (· * momentKernel k s z) (joint_thresholds hg hn p A
      (fun i => (hz i (mem_univ i)).1) (fun i => (hu i).trans (hl i))
      (fun i => (hu i).trans (hb i)))
  exact ⟨hi, Integrable.congr hj heq, he.trans (integral_congr_ae heq)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
