import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Local.BorderedSource.FrickeExhaustion

/-! The geometric forgetful maps of the original marked child families
produce exactly the unmarked joint point used by the child WP tests. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W₀ : ClassicalWPSource B) (S : ClassicalBorderedSlices W₀)
    {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- Forget the markings in the original joint child point, using the given
physical length vector and the same original measure identifications. -/
def markedParametersToCutModuli (x : MarkedParameters W₀ D st) :
    CutModuli (W0 := W₀) (D := D) S st :=
  ⟨x.1, fun c => (S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x.1 c).nonnegative
    (WP.V5.Local.BorderedWP.forgetMarking (pieceReference W₀ D st c) _ (x.2 c))⟩

/-- The actual varying-length forgetful map is measurable on the whole
original marked child parameter space. -/
theorem measurable_markedParametersToCutModuli :
    Measurable (markedParametersToCutModuli W₀ S D st) := by
  apply measurable_comap_iff.mpr
  have hMark : Measurable (markedParametersToTotal W₀ D st) := comap_measurable _
  have hForget (c : Fin D.components) : Measurable (totalForgetMarking (pieceReference W₀ D st c) (zeroSlots D c)) :=
    (continuous_totalForgetMarking _ _).measurable
  have hEq : cutModuliToTotal W₀ S D st ∘ markedParametersToCutModuli W₀ S D st =
      (fun v : (Fin r → ℝ) × (∀ c, PieceMarkedTotal W₀ D st c) =>
        (v.1, fun c => totalForgetMarking _ _ (v.2 c))) ∘ markedParametersToTotal W₀ D st := by
    funext x
    apply Prod.ext
    · rfl
    funext c
    change moduliSlice (pieceReference W₀ D st c) (cutLengthFace D x.1 c)
      (((S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x.1 c).nonnegative).symm
        ((S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x.1 c).nonnegative
          (WP.V5.Local.BorderedWP.forgetMarking (pieceReference W₀ D st c) _ (x.2 c)))) =
      totalForgetMarking (pieceReference W₀ D st c) (zeroSlots D c)
        (markedSlice (pieceReference W₀ D st c) (cutLengthFace D x.1 c) (x.2 c))
    rw [MeasurableEquiv.symm_apply_apply]
    induction x.2 c using Quot.ind with
    | _ rho => rfl
  rw [hEq]
  exact (measurable_fst.prodMk (measurable_pi_iff.mpr fun c =>
    (hForget c).comp ((measurable_pi_apply c).comp measurable_snd))).comp hMark

/-- The original child observable remains measurable when a physical twist
coordinate is retained. -/
theorem measurable_twistedMarkedParametersToCutModuli :
    Measurable (fun x : TwistedMarkedParameters W₀ D st => markedParametersToCutModuli W₀ S D st x.1) :=
  (measurable_markedParametersToCutModuli W₀ S D st).comp
    (measurable_fst.comp (comap_measurable (twistedMarkedParametersToProduct W₀ D st)))

end WP.V5.GenuineChildCut
