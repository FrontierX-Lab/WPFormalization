import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSquareTest

/-! Exact corrections to the squared curvature in the localized projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch
open Forget

variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs} {F : Descent.MarkedMap S R}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}

namespace Aligned

variable (J : Aligned F.map U V D (dimension_succ hr)) (ho : Oriented D)
open AtlasUnion
include J ho

variable {A : DetFrames P} (b : Connections S) (t : LogConnection R A)

theorem of_corrected (ξ : (realDiagram S).forms 3)
    (η : (realDiagram R).forms 1)
    (ht : MatrixTest (dimension_succ hr) V U D
      ((realDiagram S).wedge (b 0).curvature (b 0).curvature + (realDiagram S).differential 3 ξ)
      (t.curvature + (realDiagram R).differential 1 η)) :
    Descent.SquareTest F U V b t := by
  obtain ⟨γ, hγ, hg⟩ := corrected_inc R (p := 1) rfl ⟨t.curvature, t.differential_curvature⟩ η
  let b' : (realDiagram S).closedForms 2 :=
    ⟨(b 0).curvature, (b 0).differential_curvature⟩
  obtain ⟨β, hβ, hb⟩ := corrected_inc S (p := 2) rfl ((realDiagram S).closedWedge 2 2 b' b') ξ
  apply J.of_matrix (hr := hr) ho b t β γ ((FibreCharts.square_form S (b 0)).trans hβ) hγ
  rw [hb, hg]
  exact ht

end Aligned

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
