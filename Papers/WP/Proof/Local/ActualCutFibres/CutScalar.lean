import Papers.WP.Proof.Local.ActualCutFibres.QuotientScalar
import Papers.WP.Proof.Local.DecoratedCut.Relabelling

/-! Genuine same-G actual-cut scalar and its one TOTAL-quotient restriction.
The remaining total Borel goal is explicit; no slice-by-slice measurability or
pointwise native-coordinate choice is used to assert joint measurability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal
universe u v w z
namespace WP.V5.ActualCutFibres
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.DecoratedCutCandidate
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {T : MulticurveTopology.{u,v,w,z} G H} {g n r : ℕ} (o : T.Orbit g n r)
  (Phi : {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
  (hPhi : ∀ Gamma Delta q,
    Gamma.val.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.val.group → Phi Gamma=Phi Delta)

def componentScalar (c : Fin (T.cut o).components) (t : CutModuli (W0:=W0) (o:=o) S) : ℝ≥0∞ :=
  moduliScalar (pieceReference W0 o c) Phi hPhi ((T.cut o).boundaryLengths t.1.val c)
    (((S.typeSource _ _ (T.cut_stable o c)).toOriginal _
      (cutLengthFace o t.1 c).nonnegative).symm (t.2 c))

theorem componentScalar_of_representedBy (c : Fin (T.cut o).components)
    (t : CutModuli (W0:=W0) (o:=o) S) (rho : PieceRepresentation W0 o t.1.val c)
    (hrho : representedBy W0 S o t c rho) :
    componentScalar W0 S o Phi hPhi c t =
      Phi (representedCoreGroup (pieceReference W0 o c) ((T.cut o).boundaryLengths t.1.val c) rho) := by
  change (S.typeSource _ _ (T.cut_stable o c)).toOriginal _
    (cutLengthFace o t.1 c).nonnegative (BorderedWP.toModuli rho)=t.2 c at hrho
  unfold componentScalar
  rw [←hrho]
  simp only [MeasurableEquiv.symm_apply_apply]
  rfl

theorem componentScalar_eq_total (c : Fin (T.cut o).components)
    (t : CutModuli (W0:=W0) (o:=o) S) :
    componentScalar W0 S o Phi hPhi c t =
      totalModuliScalar (pieceReference W0 o c) Phi hPhi (zeroSlots o c)
        ((cutModuliToTotal (W0:=W0) (S:=S) (o:=o) t).2 c) := by
  unfold componentScalar
  exact (totalModuliScalar_moduliSlice (pieceReference W0 o c) Phi hPhi
    (cutLengthFace o t.1 c)
    (((S.typeSource _ _ (T.cut_stable o c)).toOriginal _
      (cutLengthFace o t.1 c).nonnegative).symm (t.2 c))).symm

/-- Conditional composition helper ONLY. The total-quotient Borel proof is a
separate unsolved obligation until supplied for the actual support fibre. -/
theorem componentScalar_measurable_of_total (c : Fin (T.cut o).components)
    (hTotal : TotalScalarBorelTarget (pieceReference W0 o c) Phi hPhi (zeroSlots o c)) :
    Measurable (fun t : CutModuli (W0:=W0) (o:=o) S => componentScalar W0 S o Phi hPhi c t) := by
  have hs : Measurable (fun t : CutModuli (W0:=W0) (o:=o) S =>
      (cutModuliToTotal (W0:=W0) (S:=S) (o:=o) t).2 c) :=
    (measurable_pi_apply c).comp (measurable_snd.comp
      (comap_measurable (cutModuliToTotal (W0:=W0) (S:=S) (o:=o))))
  have hm := hTotal.comp hs
  simpa only [Function.comp_def, ←componentScalar_eq_total W0 S o Phi hPhi c] using hm

end WP.V5.ActualCutFibres
