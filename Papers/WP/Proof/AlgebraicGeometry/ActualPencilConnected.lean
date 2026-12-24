import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPrestableField
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected

/-! The unit of the pencil defines a nonempty connected field scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
open WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {C : Coordinates X} {m r : ℕ} (B : AffineFrame q C (weight m r) none)

include B

theorem nonempty : Nonempty X := by
  by_contra h
  apply (zero_ne_one : (0 : K) ≠ 1)
  apply B.constants.1
  apply X.IsSheaf.section_ext
  intro x _
  exact (h ⟨x⟩).elim

theorem connected : ConnectedSpace X := by
  let _ := B.nonempty
  exact actualFieldScheme_connected_of_groundConstants_surjective q B.constants.2

theorem field_conditions [IsProper q] (hn : AtWorstNodal q) :
    ConnectedSpace X ∧ IsReduced X ∧ PrestableFieldFibre q r :=
  ⟨B.connected, atWorstNodal_isReduced q hn, B.prestable hn⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame
