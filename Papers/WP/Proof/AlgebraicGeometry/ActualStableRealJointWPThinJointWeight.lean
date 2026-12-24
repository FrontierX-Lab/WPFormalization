import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinJointRadius

/-! Weighted single-orbit counting on the all-cusp parent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

open Physical.Surgery WP.V5.Local.BorderedWP
open ComplexEtale ComplexEtale.Forget

variable (hr : 2 < 2 * g + n)
local notation "S₁" => Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
    {t : Fin n}

theorem weighted_count (h : Ends (S₁) 0 t.succ w) {R : ℝ}
    (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound)
    (u : ℝ → ℝ≥0∞) (x : (S₁).X) :
    wordSeries w (fun z => (Ioo 0 R).indicator u z.2) x =
      {q | pairMoment 0 t.succ q < R ^ 2 / 2}.indicator
        (fun q => u (Real.sqrt (2 * pairMoment 0 t.succ q))) ((S₁).proj x) := by
  let a := u (Real.sqrt (2 * pairMoment 0 t.succ ((S₁).proj x)))
  have ha :
      wordSeries w (fun z => (Ioo 0 R).indicator u z.2) x =
      a * wordSeries w (fun z => (Ioo 0 R).indicator (fun _ => 1) z.2) x := by
    rw [sum_orbit,sum_orbit,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro v
    by_cases hv : (readWords (S := S₁) x v.val).2 ∈ Ioo 0 R
    · simp only [indicator_of_mem hv,mul_one,a,read_radius hr h hl hb x v hv]
    simp only [indicator_of_notMem hv,mul_zero]
  rw [ha,ShortExit.quotient_count hr h hR hl hb]
  by_cases he : pairMoment 0 t.succ ((S₁).proj x) < R ^ 2 / 2
  · simp [he,a]
  simp [he]

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
