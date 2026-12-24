import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualDomainInjectiveCell
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellInjectivity

/-! The actual framed chart has its original physical area density. The
original quotient L2 representative therefore gives L2 on the entire true
closed radial period cell, with no selected-measure or finiteness field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial Axial.Classification

theorem actualCutLiftFermiChart_symm_measurePreserving (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma) :
    MeasurePreserving (actualCutLiftFermiChart Gamma c delta).symm
      (physicalFermiArea (Classes.length Gamma c)) volume := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper : Classes.length Gamma c = translationLength gamma :=
    representedAxis_period_eq Gamma u gamma hdeck
  have hm := (measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ
    (delta : SL(2, ℝ))) volume).comp (axialFermiChart_symm_measurePreserving gamma hg)
  rw [hper]
  convert hm using 1
  funext p
  exact actualCutLiftFermiChart_symm Gamma c delta p

theorem actual_caller_closed_cell_memLp (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ)
    (c : Classes.Primitive Gamma) (delta : Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (lo high : ℝ)
    (hwidth : ∀ r ∈ Icc lo high, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (hsub : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo high ×ˢ Ico (0 : ℝ) 1) ⊆ pieceDomain Gamma F z)
    (base : pieceDomain Gamma F z) {p : ℝ≥0∞}
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hu : MemLp u p (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z))) :
    MemLp (fun q : Plane => u (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z)
      base ((actualCutLiftFermiChart Gamma c delta).symm q))) p
        ((physicalFermiArea (Classes.length Gamma c)).restrict
          (Icc lo high ×ˢ Ico (0 : ℝ) 1)) := by
  let e := actualCutLiftFermiChart Gamma c delta
  let S := e.symm '' (Icc lo high ×ˢ Ico (0 : ℝ) 1)
  have hS : MeasurableSet S := e.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Icc.prod measurableSet_Ico)
  have hinj := actual_child_lift_closed_cell_projection_inj Gamma F z c delta hi lo high hwidth
  have hp := actual_domain_projection_injective_piece (pieceGroup Gamma F z)
    (pieceDomain Gamma F z) (pieceDomain_invariant Gamma F z) (pieceDomain_closed Gamma F z)
    base hS hsub hinj
  have he := (actualCutLiftFermiChart_symm_measurePreserving Gamma c delta).restrict_preimage hS
  rw [preimage_image_eq _ e.symm.injective] at he
  exact (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving (hp.comp he)

end WP.V5.Stage1.FermiCollar
