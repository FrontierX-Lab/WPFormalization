import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLaurentCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover

/-! The actual field curve of a framed pencil has the prescribed numerical genus.
Consequently nodality suffices to prove the original prestable field-fibre conditions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {C : Coordinates X} {m r : ℕ} (B : AffineFrame q C (weight m r) none)

include B

theorem finiteH1 : Module.Finite K (nativeStructureCohomology q 1) :=
  Module.Finite.equiv B.nativeH1.symm

theorem genus : Module.finrank K (nativeStructureCohomology q 1) = r := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using B.nativeH1.finrank_eq

theorem prestable [IsProper q] (hn : AtWorstNodal q) : PrestableFieldFibre q r :=
  ⟨inferInstance, B.dimension, B.constants, B.finiteH1, B.genus, hn⟩

theorem prestable_of_fibres [IsProper q] (hn : HasActualNodalFieldFibres q) :
    PrestableFieldFibre q r := by
  apply B.prestable
  exact atWorstNodal_transport (asIso (pullback.fst q (𝟙 _))) q
    (by rw [← Category.comp_id (pullback.snd q (𝟙 _))]; exact pullback.condition)
    (hn K (𝟙 _))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame
