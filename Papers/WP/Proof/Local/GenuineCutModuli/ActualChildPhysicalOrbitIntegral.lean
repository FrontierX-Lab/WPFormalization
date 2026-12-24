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
set_option maxHeartbeats 1000000

open Set Function MeasureTheory
open scoped MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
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
local notation "μ" c:max => BorderedWP.markedFNMeasure ((F c).family.coordinates (L c).val (L c).nonnegative)
local notation "ν" c:max => G.wpMeasure (D.genus c) (D.boundaryCount c) (L c).val
local notation "q" c:max => (F c).originalChildQuotient (L c).val (L c).nonnegative


/-- The fixed-length quotient of the full marked child product uses each
child's own original WP orbifold measure. The physical box contributes the
product of its true primitive lengths. -/
theorem lintegral_actual_child_product_with_physical_periods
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
    (f : PieceTuple (G := G) D x.val → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (fun c => (q c) (p.2 c)) * weight p ∂volume.prod (Measure.pi fun c => μ c)) =
      (∫⁻ y, f y ∂pieceWP (G := G) D x.val) * ∏ i, ENNReal.ofReal (x.val i) := by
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
  choose σ hσ hRight using fun c : Fin D.components =>
    (F c).exists_measurable_originalChildQuotient_section (L c).val (L c).nonnegative
  let s (y : PieceTuple (G := G) D x.val) (c : Fin D.components) : Y c := σ c (y c)
  have hs : Measurable s := measurable_pi_iff.mpr fun c => (hσ c).comp (measurable_pi_apply c)
  have hS : RightInverse s π := fun y => funext fun c => hRight c (y c)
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
  rw [←volume_physicalTwistBox x]
  exact lintegral_physical_twist_and_child_orbits x (Measure.pi fun c => μ c)
    (pieceWP (G := G) D x.val) π s hπMeas hs hS hOrbit hPres C e shift hAct weight hw hWeight f hf

end WP.V5.GenuineChildCut
