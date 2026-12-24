import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonSectorNeighborhood
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonTerminalDart
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The two oriented sides of an outgoing dart have exactly the original
ray as their floor. A side meets the next outgoing dart at its written
radial seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- The counterclockwise side uses the next gap and the clockwise side
uses the preceding gap of the actual sorted rotation. -/
def orientedVertexRail {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (ccw : Bool) (s r : ℝ) : ℂ :=
  if ccw then ribbonHalfCorner a i false s r
  else ribbonHalfCorner a ((finRotate n).symm i) true s r

theorem orientedVertexRail_floor {n : ℕ} (a : Fin n → ℝ)
    (i : Fin n) (ccw : Bool) (s : ℝ) :
    orientedVertexRail a i ccw s 0 = s • unitRay (a i) := by
  cases ccw
  · change s • unitRay (cyclicSectorEnd a ((finRotate n).symm i)) +
      (0 : ℝ) • unitRay ((a ((finRotate n).symm i) +
        cyclicSectorEnd a ((finRotate n).symm i)) / 2) = _
    rw [zero_smul,add_zero,unitRay_cyclicSectorEnd,Equiv.apply_symm_apply]
  · simp [orientedVertexRail,ribbonHalfCorner]

theorem orientedVertexRail_seam {n : ℕ} (a : Fin n → ℝ)
    (i : Fin n) (r : ℝ) :
    orientedVertexRail a i true 0 r = orientedVertexRail a (finRotate n i) false 0 r := by
  change ribbonHalfCorner a i false 0 r =
    ribbonHalfCorner a ((finRotate n).symm (finRotate n i)) true 0 r
  rw [Equiv.symm_apply_apply]
  simp only [ribbonHalfCorner,zero_smul,zero_add]

/-- At positive radial levels the two physical rails have the prescribed
signed transversality along their actual outgoing ray. -/
theorem orientedVertexRail_transverse {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hOrd : StrictMono a)
    (hWidth : ∀ i, a i < a ⟨0, by omega⟩ + 2 * Real.pi)
    (i : Fin n) (ccw : Bool) (s r : ℝ) (hr : 0 < r) :
    0 < (if ccw then 1 else -1 : ℝ) *
      cross (unitRay (a i)) (orientedVertexRail a i ccw s r) := by
  let k := (finRotate n).symm i
  have hk : finRotate n k = i := (finRotate n).apply_symm_apply i
  have hRay : unitRay (cyclicSectorEnd a k) = unitRay (a i) := by
    rw [unitRay_cyclicSectorEnd,hk]
  have hCrossAdd (x y z : ℂ) : cross x (y + z) = cross x y + cross x z := by
    simp only [cross, Complex.add_re, Complex.add_im]
    ring
  cases ccw
  · obtain ⟨h₁,h₂⟩ := cyclic_angle_gap hn a hOrd hWidth k
    have hC := (oriented_corner_midpoint h₁ h₂).2
    change 0 < (-1 : ℝ) * cross (unitRay (a i))
      (s • unitRay (cyclicSectorEnd a k) + r • unitRay ((a k + cyclicSectorEnd a k)/2))
    rw [hRay,hCrossAdd,cross_smul_right,cross_smul_right,
      WP.Geometry.EuclideanConvexFan.cross_self,mul_zero,zero_add, cross_swap]
    change 0 < cross (unitRay ((a k + cyclicSectorEnd a k)/2)) (unitRay (cyclicSectorEnd a k)) at hC
    rw [hRay] at hC
    have h := mul_pos hr hC
    linarith only [h]
  · obtain ⟨h₁,h₂⟩ := cyclic_angle_gap hn a hOrd hWidth i
    have hC := (oriented_corner_midpoint h₁ h₂).1
    change 0 < (1 : ℝ) * cross (unitRay (a i))
      (s • unitRay (a i) + r • unitRay ((a i + cyclicSectorEnd a i)/2))
    rw [hCrossAdd,cross_smul_right,cross_smul_right,
      WP.Geometry.EuclideanConvexFan.cross_self,mul_zero,zero_add,one_mul]
    exact mul_pos hr hC

/-- The terminal cap has the same signed transverse orientation as the
ordinary rails as soon as its written longitudinal parameter is positive. -/
theorem terminalDartCap_transverse (ccw : Bool) (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    0 < (if ccw then 1 else -1 : ℝ) * (terminalDartCap ccw s r).im := by
  have hS := Real.sqrt_pos.2 hs
  have hCap : (terminalDartCap ccw s r).im =
      2 * (if ccw then Real.sqrt s else -Real.sqrt s) * r := by
    change ((((if ccw then Real.sqrt s else -Real.sqrt s : ℝ) : ℂ) + r * Complex.I)^2).im = _
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hCap]
  cases ccw <;> dsimp <;> nlinarith only [mul_pos hS hr]

/-- Both terminal half-rails are smooth whenever the actual longitudinal
coordinate is positive, including for signed radial coordinates. -/
theorem terminalDartCap_contDiffAt (b : Bool) (s r : ℝ) (hs : 0 < s) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => terminalDartCap b p.1 p.2) (s,r) := by
  have hS : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.sqrt p.1) (s,r) :=
    (Real.contDiffAt_sqrt hs.ne').comp _ contDiffAt_fst
  have hC : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (Real.sqrt p.1 : ℂ)) (s,r) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ hS
  have hR : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.2 : ℂ) * Complex.I) (s,r) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd).mul contDiffAt_const
  cases b
  · change ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => (((-Real.sqrt p.1 : ℝ) : ℂ) + p.2 * Complex.I)^2) (s,r)
    simpa only [Complex.ofReal_neg] using ((hC.neg).add hR).pow 2
  · exact (hC.add hR).pow 2

end WP.V5.Stage1.GeodesicNeighborhood
