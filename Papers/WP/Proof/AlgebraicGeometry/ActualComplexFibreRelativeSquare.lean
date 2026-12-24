import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCorrection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeEnergy

/-! The Hessian of the energy of two sections in general position equals
the push of the actual curvature square. Separation is needed only along
the reference fibre and on the supports of the chosen partition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open WP.Geometry.Cohomology

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}

namespace Cover

variable (C : Cover ι J x) (f : Field C) (A : Curvature C) (u v : E)

local notation "a" => ver E 1
local notation "b" => ver E Complex.I

variable (g : Field C) (hJ : ∀ r, J (J r) = -r)

def height := C.value f A + C.value g (Curvature.correction hJ A f)

def Separate : Prop := ∀ i z, (x, z) ∈ tsupport (C.weight i i) →
    (∀ r s, hessian (product J) (f.val i) r s (x, z) = coefficients (A.form i) r s (x, z)) ∨
    (∀ r s, hessian (product J) (g.val i) r s (x, z) = coefficients (A.form i) r s (x, z))

def square (i : ι) (z : ℂ) := C.weight i i (x, z) *
  actualRealContinuousWedge 2 2 (A.form i (x, z)) (A.form i (x, z)) ![hor u, hor v, a, b]

theorem identity (hs : C.Separate f A g) (i : ι) (z : ℂ) :
    C.weight i i (x, z) * (wedge J (f.val i) (A.form i) u v (x, z) +
      wedge J (g.val i) ((Curvature.correction hJ A f).form i) u v (x, z)) =
        C.square A u v i z := by
  rw [square, ← read_wedge, wedge, wedge, Curvature.correction_eq]
  by_cases hz : (x, z) ∈ tsupport (C.weight i i)
  · apply congrArg (C.weight i i (x, z) * ·)
    rcases hs i z hz with he | he
    · simp [twoTwo, he]
    · simp only [twoTwo, he, Pi.sub_apply]
      ring
  · simp [(notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds]

theorem push_square (hs : C.Separate f A g) :
    hessian J (C.height f A g hJ) u v x = ∑ i, ∫ z, C.square A u v i z := by
  rw [height, combined]
  exact Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (Eventually.of_forall (C.identity f A u v g hJ hs i))

include hJ in
theorem integrable_square (hs : C.Separate f A g) (i : ι) :
    Integrable (C.square A u v i) := by
  refine ((C.wedge_int f A u v i).add
    (C.wedge_int g (Curvature.correction hJ A f) u v i)).congr ?_
  filter_upwards with z
  simp only [Pi.add_apply, ← mul_add]
  exact C.identity f A u v g hJ hs i z

end Cover

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
