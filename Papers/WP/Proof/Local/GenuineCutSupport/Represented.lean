import Papers.WP.Proof.Local.GenuineCutSupport.Objects

/-! Exact representative formula for the actual fibre; no arbitrary decoder,
new measure, normalization or source point is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.CutSupport
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

theorem componentFibre_of_representedBy (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (c : Fin D.components) (t : CutModuli (W0:=W0) (D:=D) S st)
    (rho : PieceRepresentation W0 D st t.1.val c)
    (hrho : representedBy W0 S D st t c rho) :
    componentFibre W0 S D st R j f hf c t =
      actualFibre R j f (representedCoreGroup (pieceReference W0 D st c)
        (D.boundaryLengths t.1.val c) rho) := by
  unfold componentFibre cutModuliToTotal
  rw [totalActualFibre_moduliSlice]
  change (S.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D t.1 c).nonnegative (toModuli rho)=t.2 c at hrho
  rw [←hrho]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

end WP.V5.CutSupport
