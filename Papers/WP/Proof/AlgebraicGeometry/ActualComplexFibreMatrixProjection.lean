import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSquareCoefficients

/-! The scalar matrix of the four-form gives the logarithmic square comparison.
Both sides allow explicit differential corrections, with the uncorrected case included. -/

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

open scoped TensorProduct
open Equiv

section Corrections

variable {ι : Type} {g n d : ℕ} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs)

set_option maxHeartbeats 840000 in
-- Compare the differential image with the actual quotient of closed forms.
theorem corrected_inc {p n : ℕ} (h : n + 1 = 2 * p)
    (α : (realDiagram R).closedForms (2 * p)) (η : (realDiagram R).forms n) :
    ∃ α' : (realDiagram R).closedForms (2 * p),
      incForm R p α = incForm R p α' ∧
      α'.val = α.val + (h ▸ (realDiagram R).differential n η) := by
  have he : ∃ z ∈ (realDiagram R).exactForms (2 * p),
      z.val = (h ▸ (realDiagram R).differential n η : (realDiagram R).forms (2 * p)) := by
    generalize 2 * p = m at h ⊢
    subst m
    rw [OpenSmoothChartArrows.exactForms_succ]
    exact ⟨_, ⟨η, rfl⟩, rfl⟩
  obtain ⟨z, hz, hv⟩ := he
  refine ⟨α + z, ?_, ?_⟩
  · unfold incForm
    have hq : ((realDiagram R).exactForms (2 * p)).mkQ z = 0 := by
      apply LinearMap.mem_ker.mp
      rw [Submodule.ker_mkQ]
      exact hz
    apply congrArg (DirectSum.of (realDiagram R).evenClass p)
    rw [map_add, hq, add_zero]
  · rw [← hv]
    rfl

end Corrections

variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}
    (J : Adapted F U V D (dimension_succ hr)) (ho : Oriented D)

open AtlasUnion
variable {A : DetFrames P} (b : Connections S) (t : LogConnection R A)

include J ho

theorem Adapted.square_of_matrix (β : (realDiagram S).closedForms 4)
    (γ : (realDiagram R).closedForms 2)
    (hβ : (b 0).inEvenRing ^ 2 = incForm S 2 β) (hγ : t.inEvenRing = incForm R 1 γ)
    (ht : MatrixTest (dimension_succ hr) V U D β.val γ.val) : SquareTest F U V b t := by
  apply J.squareTest (hr := hr) ho b t β γ hβ hγ
  intro i hi j
  exact test_coefficient (dimension_succ hr) V U D β.val γ.val ht
    (q := 2 * i) (by omega) (by rw [dimension_succ hr]; omega) j

theorem Adapted.square_of_curvature
    (ht : MatrixTest (dimension_succ hr) V U D
      ((realDiagram S).wedge (b 0).curvature (b 0).curvature) t.curvature) :
    SquareTest F U V b t :=
  J.square_of_matrix (hr := hr) ho b t _ ⟨t.curvature, t.differential_curvature⟩
    (FibreCharts.square_form S (b 0)) rfl ht

theorem Adapted.square_of_corrected (ξ : (realDiagram S).forms 3)
    (η : (realDiagram R).forms 1)
    (ht : MatrixTest (dimension_succ hr) V U D
      ((realDiagram S).wedge (b 0).curvature (b 0).curvature + (realDiagram S).differential 3 ξ)
      (t.curvature + (realDiagram R).differential 1 η)) :
    SquareTest F U V b t := by
  obtain ⟨γ, hγ, hg⟩ := corrected_inc R (p := 1) rfl ⟨t.curvature, t.differential_curvature⟩ η
  let b' : (realDiagram S).closedForms 2 :=
    ⟨(b 0).curvature, (b 0).differential_curvature⟩
  obtain ⟨β, hβ, hb⟩ := corrected_inc S (p := 2) rfl ((realDiagram S).closedWedge 2 2 b' b') ξ
  apply J.square_of_matrix (hr := hr) ho b t β γ ((FibreCharts.square_form S (b 0)).trans hβ) hγ
  rw [hb, hg]
  exact ht

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
