import Papers.WP.Proof.Geometry.TwoFrameSeparation
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification PrimitiveRoots

/-- A conjugate of a hyperbolic matrix which is one of its integer powers
has the same actual unoriented axis. We only need and prove an actual
intersection; the possible negative power is handled by reversing the line. -/
theorem axis_intersection_of_conjugate_power (A B : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (n : ℤ) (hc : B⁻¹ * A * B = A ^ n) :
    ∃ s t : ℝ, hyperbolicAxis A hA s = B • hyperbolicAxis A hA t := by
  have hn : n ≠ 0 := by
    intro hn
    have hA1 : A = 1 := by
      calc
        A = B * (B⁻¹ * A * B) * B⁻¹ := by group
        _ = 1 := by rw [hc, hn, zpow_zero]; group
    norm_num [hA1, Matrix.trace_fin_two] at hA
  let a := hyperbolicAxis A hA
  let L := translationLength A
  have ha : Isometry a := isometry_hyperbolicAxis A hA
  have hL : 0 < L := translationLength_pos A hA
  have hF : Isometry (fun t => B⁻¹ • a t) := (isometry_smul ℍ B⁻¹).comp ha
  have htrans (t : ℝ) : A ^ n • (B⁻¹ • a t) = B⁻¹ • a (t + L) := by
    rw [← hc]
    simp only [mul_smul, smul_inv_smul]
    rw [hyperbolicAxis_translates]
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hnR : (n : ℝ) < 0 := by exact_mod_cast hn
    have ha' : Isometry (fun t => a (-t)) :=
      ha.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have ht (t : ℝ) : A ^ n • a (-t) = a (-(t + (-(n : ℝ)) * L)) := by
      rw [zpow_smul_axis A a L (hyperbolicAxis_translates A hA)]
      congr 1
      ring
    obtain ⟨r, hr⟩ := HyperbolicModel.FreeLoops.axes_eq_shift (A ^ n)
      (fun t => a (-t)) (fun t => B⁻¹ • a t) ha' hF
      ((-(n : ℝ)) * L) L (mul_pos (neg_pos.mpr hnR) hL) hL ht htrans
    refine ⟨0, -r, ?_⟩
    have he := congrArg (fun z : ℍ => B • z) (hr 0)
    simpa only [zero_add, smul_inv_smul] using he
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨r, hr⟩ := HyperbolicModel.FreeLoops.axes_eq_shift (A ^ n)
      a (fun t => B⁻¹ • a t) ha hF ((n : ℝ) * L) L
      (mul_pos hnR hL) hL (zpow_smul_axis A a L (hyperbolicAxis_translates A hA) n) htrans
    refine ⟨0, r, ?_⟩
    have he := congrArg (fun z : ℍ => B • z) (hr 0)
    simpa only [zero_add, smul_inv_smul] using he

end WP.Geometry.HyperbolicCollar
