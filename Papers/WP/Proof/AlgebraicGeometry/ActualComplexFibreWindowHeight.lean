import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowGauge

/-! The two horizontal potentials define the same fibre height as the
regular expressions used near nodes. This equality needs no transition
fields on neighbouring fibres. -/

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

variable {ι : Type} [Fintype ι] {C : Cover ι (Hermitian.J d) p}
    (s : Field C) (A : Curvature C) (t : Field C)

local notation "a" => ver (Model d) 1
local notation "b" => ver (Model d) Complex.I

def regular : Regular ι (Model d) where
  wt i := C.weight i i
  first := s.val
  second := t.val
  curvature i := coefficients (A.form i) a b
  cutoff i := ⟨C.smooth i i,C.compact i⟩
  fst := s.smooth
  snd := t.smooth
  curv i := (A.closed i).smooth a b

theorem regular_height (y : Model d) :
    C.height s A t complex_square y = (regular s A t).height y := by
  have he i : hessian (product (ContinuousLinearMap.id ℝ (Model d))) (s.val i) a b =
      hessian (product (Hermitian.J d)) (s.val i) a b := by
    funext z
    obtain ⟨w,z⟩ := z
    rw [← restrict_hessian w _ (s.smooth i) z, ← restrict_hessian w _ (s.smooth i) z]
  simp only [Cover.height, Cover.value, Cover.term, Curvature.correction_eq,
    Regular.height, Regular.term, Regular.other, Regular.residual, regular, he,
    Pi.sub_apply, Pi.add_apply, Finset.sum_apply, mul_assoc]

def local_symbol (hs : C.Separate s A t)
    (he : ∀ᶠ y in 𝓝 p, f y = (regular s A t).height y) : Symbol f p where
  Index := ι
  finite := inferInstance
  cover := C
  first := s
  second := t
  curvature := A
  separate := hs
  incoming _ := 1
  analytic := analyticAt_const
  nonzero := one_ne_zero
  energy := by
    filter_upwards [he] with y hy
    rw [regular_height,hy,map_one,Real.log_one,add_zero]

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
