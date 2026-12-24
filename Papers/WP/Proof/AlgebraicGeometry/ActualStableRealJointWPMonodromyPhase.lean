import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiSmoothDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPIntrinsicGradient

/-! Rotations, marked stabilizers and their actual Cayley phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff UpperHalfPlane MatrixGroups ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof
open WP.Analysis.PlanarRegularity

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}


def fixedRoot (A : SL₂) : ℂ := ⟨A 0 0, A 0 1⟩

theorem fixed_entries {A : SL₂} (ha : A • i₀ = i₀) :
    A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0 :=
  (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (g := Matrix.SpecialLinearGroup.mapGL ℝ A)
    (by simp)).mp ha

theorem fixed_unit {A : SL₂} (ha : A • i₀ = i₀) : ‖fixedRoot A‖ = 1 := by
  obtain ⟨hd, hb⟩ := fixed_entries ha
  have he := A.property
  rw [Matrix.det_fin_two, ← hd, hb] at he
  have hs : ‖fixedRoot A‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change A 0 0 * A 0 0 + A 0 1 * A 0 1 = 1
    rw [hb]
    linarith
  nlinarith [norm_nonneg (fixedRoot A)]

theorem fixed_phase {A : SL₂} (ha : A • i₀ = i₀) (w : ℍ) :
    cayley (A • w) = fixedRoot A ^ 2 * cayley w := by
  obtain ⟨hd, hb⟩ := fixed_entries ha
  have h : fixedRoot A * conj (fixedRoot A) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, fixed_unit ha]
    norm_num
  have he : fixedRoot A = A 0 0 + (A 0 1 : ℂ) * Complex.I :=
    (Complex.re_add_im (fixedRoot A)).symm
  have ht : conj (fixedRoot A) = A 0 0 - (A 0 1 : ℂ) * Complex.I := by
    rw [he, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [cayley_smul]
  have hn : ((A 0 0 : ℂ) - Complex.I * A 1 0) * w +
      ((A 0 1 : ℂ) - Complex.I * A 1 1) = fixedRoot A * (w - Complex.I : ℂ) := by
    rw [he, hb, ← hd]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hd' : ((A 0 0 : ℂ) + Complex.I * A 1 0) * w +
      ((A 0 1 : ℂ) + Complex.I * A 1 1) = conj (fixedRoot A) * (w + Complex.I : ℂ) := by
    rw [ht, hb, ← hd]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hn, hd', cayley, mul_div_mul_comm, ← inv_eq_of_mul_eq_one_right h,
    div_inv_eq_mul, sq]

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
