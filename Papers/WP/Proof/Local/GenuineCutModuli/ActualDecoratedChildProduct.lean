import Papers.WP.Proof.Local.GenuineCutModuli.ActualDecoratedTwistIntegral
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildOrbifoldFibre
import Papers.WP.Proof.Local.GenuineCutModuli.MeasuredChildOrbitProduct
import Papers.WP.Proof.Local.GenuineCutModuli.PhysicalTwistOrbitFubini
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.QuotientMeasureRelabelling

/-! Integrate exactly the original child product on a fixed physical
length face from the actual parent oriented action and normalized weight. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W₀ : ClassicalWPSource B) (J : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)

local notation "S" c:max => W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "F" c:max => J.typeSource (D.genus c) (D.boundaryCount c) (st c)
local notation "L" c:max => cutLengthFace D x c
local notation "P" c:max => pieceReference W₀ D st c
local notation "H" c:max => MappingClass (P c) (S c).markingGroup
local notation "Y" c:max => BorderedWP.MarkedClass (P c) (L c).val
local notation "Q" c:max => G.Moduli (D.genus c) (D.boundaryCount c) (L c).val
local notation "μ" c:max =>
  BorderedWP.markedFNMeasure ((F c).family.coordinates (L c).val (L c).nonnegative)
local notation "ν" c:max => G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val
local notation "q" c:max => (F c).originalChildQuotient (L c).val (L c).nonnegative


/-- Use the same measurable markings for every twist and every observable. -/
def jointTwistSection (y : PieceTuple (G := G) D x.val) (c : Fin D.components) : Y c :=
  ((F c).exists_measurable_originalChildQuotient_section (L c).val
    (L c).nonnegative).choose (y c)

theorem jointTwistSection_spec :
    Measurable (jointTwistSection W₀ J D st x) ∧
    ∀ y c, (q c) (jointTwistSection W₀ J D st x y c) = y c := by
  have hs (c : Fin D.components) :=
    ((F c).exists_measurable_originalChildQuotient_section (L c).val (L c).nonnegative).choose_spec
  exact ⟨measurable_pi_iff.mpr fun c => (hs c).1.comp (measurable_pi_apply c),
    fun y c => (hs c).2 (y c)⟩

set_option maxHeartbeats 1000000 in
-- The full dependent product carries each labelled component and its marked action.
/-- Full physical fibre formula, retaining the actual twist coordinate. -/
theorem lintegral_decorated_child_product
    {K : Type*} [Group K] [Countable K]
    [MulAction K ((Fin r → ℝ) × (∀ c, Y c))]
    (e : (∀ c, H c) × (Fin r → ℤ) ≃ K)
    (shift : (∀ c, H c) → (∀ c, Y c) → Fin r → ℝ)
    (hAct :
      let _ (c : Fin D.components) : MulAction (H c) (Y c) :=
        ((F c).family.action (L c).val (L c).nonnegative).action
      ∀ h m t y, e (h,m) • (t,y) = (shift h y + physicalTwistPeriodVector x m + t,h • y))
    (weight : ((Fin r → ℝ) × (∀ c, Y c)) → ℝ≥0∞) (hw : Measurable weight)
    (hWeight : ∀ p, (∑' k : K, weight (k • p)) = 1)
    (f : ((Fin r → ℝ) × (∀ c, Y c)) → ℝ≥0∞) (hf : Measurable f)
    (hi : ∀ (k : K) p, f (k • p) = f p) :
    (∫⁻ p, f p * weight p ∂volume.prod (Measure.pi fun c => μ c)) =
      ∫⁻ t in physicalTwistBox x, ∫⁻ y : PieceTuple (G := G) D x.val,
        f (t,jointTwistSection W₀ J D st x y) ∂pieceWP (G := G) D x.val := by
  let _ (c : Fin D.components) : MulAction (H c) (Y c) :=
    ((F c).family.action (L c).val (L c).nonnegative).action
  classical
  let _ (c : Fin D.components) : Countable (H c) :=
    mappingClass_countable (F c).family (L c).val (L c).nonnegative
  let _ (c : Fin D.components) : IsFiniteMeasure (ν c) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st c) (L c).nonnegative)⟩
  let _ (c : Fin D.components) : SigmaFinite (μ c) := by
    let _ : SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
        rw [positiveCoordinateMeasure_map]; infer_instance)
    unfold BorderedWP.markedFNMeasure
    let chart := ((F c).family.coordinates (L c).val (L c).nonnegative).chart
    exact chart.symm.toMeasurableEquiv.measurableEmbedding.sigmaFinite_map
  have hπ : ∀ c : Fin D.components, Measurable (q c) :=
    fun c => (F c).measurable_originalChildQuotient (L c).val (L c).nonnegative
  let π (y : ∀ c, Y c) : PieceTuple (G := G) D x.val := fun c => (q c) (y c)
  have hπMeas : Measurable π := measurable_pi_iff.mpr fun c => (hπ c).comp (measurable_pi_apply c)
  let s := jointTwistSection W₀ J D st x
  have hs : Measurable s := (jointTwistSection_spec W₀ J D st x).1
  have hS : RightInverse s π := fun y => funext (jointTwistSection_spec W₀ J D st x |>.2 y)
  have hOrbit (y z : ∀ c, Y c) : π y = π z ↔ ∃ h : ∀ c, H c, h • y = z := by
    let hEq (c : Fin D.components) := (F c).originalChildQuotient_eq_iff
      (L c).val (L c).nonnegative (y c) (z c)
    constructor
    · intro h
      choose k hk using fun c : Fin D.components => (hEq c).mp (congrFun h c)
      exact ⟨k,funext hk⟩
    · rintro ⟨k,hk⟩
      exact funext fun c => (hEq c).mpr ⟨k c,congrFun hk c⟩
  have hPres (k : ∀ c, H c) : MeasurePreserving (fun y : ∀ c, Y c => k • y)
      (Measure.pi fun c => μ c) (Measure.pi fun c => μ c) :=
    measurePreserving_pi (fun c => μ c) (fun c => μ c) fun c =>
      ((F c).family.charts (L c).val (L c).nonnegative).marked_invariant (k c)
  let C := measuredOrbitCharts_pi (fun c => μ c) (fun c => ν c) (fun c => q c) hπ
    (fun c => (F c).originalChildOrbitCharts (L c).val (L c).nonnegative)
  let _ : SFinite (pieceWP (G := G) D x.val) := by
    change SFinite (Measure.pi fun c => ν c)
    infer_instance
  exact lintegral_decorated_physical_twists x (Measure.pi fun c => μ c)
    (pieceWP (G := G) D x.val) π s hπMeas hs hS hOrbit hPres C e shift hAct
    weight hw hWeight f hf hi

end WP.V5.GenuineChildCut
