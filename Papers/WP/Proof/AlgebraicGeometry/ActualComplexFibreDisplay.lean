import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityChange

/-! A chart of supported disk integrals for one neighbourhood of a marked
curve. The finite set of disks belongs to the neighbourhood. On a smooth
fibre the relative fields supply all the disks of the chart. -/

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


open MeasureTheory

namespace Density

structure Display (d : ℕ) where
  label : Type
  finite : Fintype label
  test : Regular label (Model d)

attribute [instance] Display.finite

namespace Display

variable {d : ℕ} (A : Display d) (x : Model d)

def slice : Slice A.label := Slice.regular A.test x

def potential := A.test.height

theorem smooth : ContDiff ℝ ∞ A.potential := A.test.smooth

theorem read : A.potential x = (A.slice x).height :=
  (Slice.regular_height A.test x).symm

variable {x} {ι : Type} [Fintype ι] {C : Cover ι (Hermitian.J d) x}
    (s : Field C) (R : Curvature C) (t : Field C) (hs : C.Separate s R t)

def full : Display d := ⟨ι, inferInstance,regular s R t⟩

def symbol (hs : C.Separate s R t) (he : A = full s R t) : Symbol A.potential x :=
  local_symbol s R t hs (by
    subst A
    exact Eventually.of_forall fun _ => rfl)

def matched (hs : C.Separate s R t)
    (h : ∀ᶠ y in 𝓝 x, Nonempty (Match (A.slice y) ((full s R t).slice y))) :
    Symbol A.potential x :=
  local_symbol s R t hs (by
    filter_upwards [h] with y hy
    exact (A.read y).trans ((Classical.choice hy).equal.trans ((full s R t).read y).symm))

end Display

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
