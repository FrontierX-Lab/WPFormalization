import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindows
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalEnergies

/-! Relative symbols in an arbitrary local holomorphic determinant
frame have the same covering, curvature form and two test functions.
Only the nonvanishing incoming factor changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative

variable {d : ℕ} {p : Model d} {f g : Model d → ℝ}


def Symbol.shift (S : Symbol f p) (c : Model d → ℂ) (hc : AnalyticAt ℂ c p) (hn : c p ≠ 0)
    (he : ∀ᶠ y in 𝓝 p, g y = f y - Real.log (Complex.normSq (c y))) :
    Symbol g p where
  Index := S.Index
  finite := S.finite
  cover := S.cover
  first := S.first
  second := S.second
  curvature := S.curvature
  separate := S.separate
  incoming y := S.incoming y * c y
  analytic := S.analytic.mul hc
  nonzero := mul_ne_zero S.nonzero hn
  energy := by
    let _ := S.finite
    filter_upwards [S.energy,he,S.analytic.continuousAt.eventually_ne S.nonzero,
      hc.continuousAt.eventually_ne hn] with y hy hgy hsy hcy
    rw [hy,hgy,map_mul,Real.log_mul (Complex.normSq_pos.mpr hsy).ne'
      (Complex.normSq_pos.mpr hcy).ne']
    ring

variable {b n u v : ℕ} {ι : Type} {Y : ι → Family b n}
    {P : Pieces Y d} {k : DetFrames P} {W : Windows k}

def Symbol.detFrame (T : Localized W) {i : ComplexEtale.Index Y} {x : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hp : p ∈ (W.patch i x hx).domain)
    (S : Symbol (T.value i x hx) p) :
    Symbol (fun y => Real.log (T.normSq i y)) p := by
  let B := W.patch i x hx
  apply S.shift B.coeff (B.analytic _ hp) (B.nonzero hp)
  filter_upwards [B.isOpen.mem_nhds hp] with y hy
  rw [T.eq_on hx hy, Localized.weight, Real.log_div (Real.exp_pos _).ne'
    (Complex.normSq_pos.mpr (B.nonzero hy)).ne', Real.log_exp]

def Symbol.window (T : Localized W) {i : ComplexEtale.Index Y} {x : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hp : p ∈ (W.patch i x hx).domain)
    (S : Symbol (fun y => Real.log (T.normSq i y)) p) :
    Symbol (T.value i x hx) p := by
  let B := W.patch i x hx
  apply S.shift (fun y => (B.coeff y)⁻¹) ((B.analytic _ hp).inv (B.nonzero hp))
    (inv_ne_zero (B.nonzero hp))
  filter_upwards [B.isOpen.mem_nhds hp] with y hy
  rw [T.eq_on hx hy, Localized.weight, Real.log_div (Real.exp_pos _).ne'
    (Complex.normSq_pos.mpr (B.nonzero hy)).ne', Real.log_exp,
    Complex.normSq_inv, Real.log_inv]
  ring

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
