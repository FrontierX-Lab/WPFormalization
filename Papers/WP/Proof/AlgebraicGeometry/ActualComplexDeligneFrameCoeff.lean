import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameCoordinate
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationDisk

/-! The pointwise frame value is the actual holomorphic disk coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology WP.Geometry.GroundSections
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

open Pieces.Moving Deligne.Symbol

variable {g n d u : ℕ} {F : StableMarkedCurveFamily (pt ℂ) g n}
    {T : Forget.Fibre.Disk F.prestable.projection}
    {i : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
    {z : ℂ}

theorem coeff_onDisk (D : Cut F d u) (hi : inFrame F (T.point z) i) :
    Evaluation.coeff T i D z = reading F ⟨D.eqn, D.grade⟩ i (T.point z) := by
  have he : readSection F (d := d) ⟨D.eqn,D.grade⟩ = (Evaluation.section_exists D).choose :=
    section_of F (Evaluation.section_exists D).choose_spec
  rw [Evaluation.coeff,reading,he,Forget.Fibre.Patch.reading_eq _ hi.inside,
    T.readOn_eq _ hi.inside]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
