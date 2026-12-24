import Papers.WP.Proof.Local.GenuineCutSupport.Objects

/-! Joint Borel measurability from the actual total holonomy quotient.
Pointwise family choices are never asserted Borel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.CutSupport
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor
open WP.V5.ActualSupportRegularity
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

theorem measurable_componentFibre (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (c : Fin D.components) :
    Measurable (componentFibre W0 S D st R j f hf c) := by
  have hm : Measurable (fun t : CutModuli (W0:=W0) (D:=D) S st =>
      (cutModuliToTotal W0 S D st t).2 c) :=
    (measurable_pi_apply c).comp (measurable_snd.comp
      (comap_measurable (cutModuliToTotal W0 S D st)))
  exact (measurable_totalActualFibre (pieceReference W0 D st c) R j f hf
    (zeroSlots D c)).comp hm

theorem measurable_carrierObservable (M : ℕ) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (carrierObservable W0 S D st M R j f hf) := by
  apply Finset.measurable_sum
  intro c _hc
  by_cases h : legitimateRoot D M c
  · simpa only [ite_eq_left h] using measurable_componentFibre W0 S D st R j f hf c
  · simpa only [ite_eq_right h] using (measurable_const :
      Measurable (fun _ : CutModuli (W0:=W0) (D:=D) S st => (0 : ℝ≥0∞)))

end WP.V5.CutSupport
