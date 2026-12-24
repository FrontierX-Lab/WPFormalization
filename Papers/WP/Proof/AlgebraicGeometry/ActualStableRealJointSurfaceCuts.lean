import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMeasuredCusp
import Papers.WP.Proof.External.Classical.ActualOnePointNefViaOneCurve

/-! The one-point surface cuts use the actual marked and logarithmic classes on the
same atlas. Their formulation is independent of the chosen cusp representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale



open WP.External MeasureTheory WP.V5.GenuineChildCut



open WP.NefFoundations

def SurfaceCuts (g : ℕ) (hg : 2 ≤ g) : Prop :=
  let r : 2 < 2 * g + 1 := by omega
  OneCurvePencil ℂ (actualIntegral r) (marked r 0) (kappa₁ r) (WP.dimension g 1)

namespace ComparisonInputs

variable {g : ℕ} (C : ComparisonInputs)


theorem atlas : OnJointAtlas C.geometry.classes :=
  physical_atlas (Physical.positive C.charts).all

theorem pencil (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    let B := C.geometry.classes g 1
    OneCurvePencil ℂ B.integral (B.psi 0) B.kappa₁ (WP.dimension g 1) := by
  obtain ⟨w,hw,e⟩ := C.atlas g 1 (by omega)
  rw [e]
  exact h

theorem common_nef (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    ∃ N : OnePointNefRealization.{0} C.theory g,
      N.realization = C.geometry.toIntersectionRealization := by
  let B := C.geometry.classes g 1
  let R : NefIntersectionCalculus B :=
    { Nef := twoClassCone (B.psi 0) B.kappa₁
      teissier := (C.pencil hg h).teissier }
  refine ⟨⟨C.geometry.toIntersectionRealization,R,?_,?_⟩,rfl⟩
  · exact ⟨1,0,zero_le_one,le_rfl,by simp [B]⟩
  · exact ⟨0,1,le_rfl,zero_le_one,by simp [B]⟩

include C in
theorem onepoint (P : WP.PsiTheory) (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  rw [WP.PsiTheory.eq_of_unique P C.theory]
  exact ⟨(C.common_nef hg h).choose⟩

end ComparisonInputs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
