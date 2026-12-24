import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedWeight

/-! The quotient of two actual line frame systems carries their difference connection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L M : OpenComplexLineFrames C}


def ratio (L M : OpenComplexLineFrames C) : OpenComplexLineFrames C where
  changeFrame a x := L.changeFrame a x / M.changeFrame a x
  smooth a := by
    simp only [div_eq_mul_inv]
    exact (L.smooth a).mul ((M.smooth a).inv (M.nonzero a))
  nonzero a x hx := div_ne_zero (L.nonzero a x hx) (M.nonzero a x hx)

def ratioIso (L M : OpenComplexLineFrames C) :
    OpenComplexLineFrameIso L (M.tensor (ratio L M)) where
  scalar _ _ := 1
  smooth _ := contDiffOn_const
  nonzero _ _ _ := one_ne_zero
  compatible a x hx := by
    change L.changeFrame a x * 1 =
      (M.changeFrame a x * (L.changeFrame a x / M.changeFrame a x)) * 1
    rw [mul_div_cancel₀ _ (M.nonzero a x hx)]

def Weight.ratioWeight (l : Weight L) (m : Weight M) : Weight (ratio L M) where
  value i x := l.value i x / m.value i x
  smooth i := (l.smooth i).div (m.smooth i) (fun x hx => (m.positive i x hx).ne')
  positive i x hx := div_pos (l.positive i x hx) (m.positive i x hx)
  compatible a x hx := by
    rw [l.compatible a x hx,m.compatible a x hx]
    simp only [ratio,norm_div,div_pow,div_mul_div_comm]

open ContinuousAlternatingMap

private theorem gauge_eq (a : A) {x : RealModel d} (hx : x ∈ C.overlap a) :
    complexLineGaugeForm (L.changeFrame a) x = complexLineGaugeForm (M.changeFrame a) x +
      complexLineGaugeForm ((ratio L M).changeFrame a) x := by
  have he : L.changeFrame a =ᶠ[𝓝 x] fun y =>
      M.changeFrame a y * (ratio L M).changeFrame a y := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
    exact (mul_div_cancel₀ _ (M.nonzero a y hy)).symm
  have hd (K : OpenComplexLineFrames C) : DifferentiableAt ℝ (K.changeFrame a) x :=
    ((K.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)).differentiableAt (by simp)
  rw [← complexLineGaugeForm_mul _ _ (hd M) (hd (ratio L M)) (M.nonzero a x hx)
    ((ratio L M).nonzero a x hx)]
  unfold complexLineGaugeForm
  rw [he.fderiv_eq, he.self_of_nhds]

def ratioConnection (D : OpenComplexLineConnection C L)
    (E : OpenComplexLineConnection C M) : OpenComplexLineConnection C (ratio L M) where
  localForm i := D.localForm i - E.localForm i
  smooth i := (D.smooth i).sub (E.smooth i)
  changeLocal a x hx := by
    let P : (RealModel d [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (RealModel d [⋀^Fin 1]→L[ℝ] ℂ) :=
      compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)
    let y := C.arrow a x
    change D.localForm (C.source a) x - E.localForm (C.source a) x =
      P (D.localForm (C.target a) y - E.localForm (C.target a) y) + _
    dsimp only [y]
    rw [D.changeLocal a x hx,E.changeLocal a x hx,_root_.map_sub,gauge_eq (M := M) a hx]
    change (P _ + (_ + _)) - (P _ + _) = (P _ - P _) + _
    abel

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
