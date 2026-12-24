import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualSmallCircumferenceCollarWidth
import Papers.WP.Proof.Geometry.PrimitiveStandardCollars

/-! The trimmed collar is the original ambient metric tube, with its genuine
primitive length. Neither its area nor its embedded width is a new premise. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar PrimitiveAxisBridge FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

theorem primitiveLoop_simple_of_period_inj (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (u : PrimitiveAxis (DeckGroup Gamma) univ)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ u.axis) (Ico 0 u.period)) :
    (primitiveLoop Gamma u).Simple := by
  intro s hs t ht he
  change (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < 1 at hs
  change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 1 at ht
  have hs' : (s : ℝ) * u.period ∈ Ico 0 u.period :=
    ⟨mul_nonneg hs.1 u.period_pos.le,
      by simpa only [one_mul] using mul_lt_mul_of_pos_right hs.2 u.period_pos⟩
  have ht' : (t : ℝ) * u.period ∈ Ico 0 u.period :=
    ⟨mul_nonneg ht.1 u.period_pos.le,
      by simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 u.period_pos⟩
  exact Subtype.ext (mul_right_cancel₀ u.period_pos.ne' (hi hs' ht' he))

theorem actual_simple_subcollar_area (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (R : ℝ)
    (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.area Gamma
      {p | infDist p (OrbitSurface.projection Gamma '' range (hyperbolicAxis gamma hgamma)) < R} =
      ENNReal.ofReal (2 * translationLength gamma * Real.sinh R) := by
  have hsub : tubePeriodStrip gamma hgamma R ⊆ tubePeriodStrip gamma hgamma
      (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) := by
    intro z hz
    rw [mem_tubePeriodStrip] at hz ⊢
    exact ⟨hz.1.trans_le hR, hz.2⟩
  rw [← projection_image_axisPeriodStrip Gamma gamma hgamma,
    OrbitSurface.area_image Gamma (measurableSet_tubePeriodStrip gamma hgamma R)
      ((simple_lift_projection_injOn_standard_strip Gamma f hf F hF gamma hend hgamma).mono hsub),
    volume_tubePeriodStrip]

def actualPrimitiveTrimmingCollar (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (c : Classes.Primitive Gamma) (b : ℝ) : Set (OrbitSurface Gamma) :=
  {p | infDist p (Classes.trace Gamma c) < physicalTrimmingRadius (Classes.length Gamma c) b}

theorem actualPrimitiveTrimmingCollar_open (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (c : Classes.Primitive Gamma) (b : ℝ) :
    IsOpen (actualPrimitiveTrimmingCollar Gamma c b) :=
  isOpen_lt (continuous_infDist_pt _) continuous_const

theorem actual_trimmed_primitive_collar_area (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (b : ℝ) (hb : Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Gamma (actualPrimitiveTrimmingCollar Gamma c b) =
      ENNReal.ofReal (2 * Real.sqrt (b ^ 2 - Classes.length Gamma c ^ 2)) := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper := representedAxis_period_eq Gamma u gamma hdeck
  have htrace := representedAxis_projected_trace_eq Gamma u gamma hgamma hdeck
  have hwidth := physical_trimming_outer_unit_lt_standard (Classes.length Gamma c) b
    (Classes.length_pos Gamma c) hb hsmall
  have hsimple := primitiveLoop_simple_of_period_inj Gamma u hi
  change u.period = translationLength gamma at hper
  change physicalTrimmingRadius u.period b + 1 <
    Real.arsinh (1 / Real.sinh (u.period / 2)) at hwidth
  have hw' : physicalTrimmingRadius (translationLength gamma) b ≤
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2)) := by
    rw [← hper]
    linarith only [hwidth]
  unfold actualPrimitiveTrimmingCollar
  change OrbitSurface.area Gamma
    {p | infDist p (OrbitSurface.projection Gamma '' range u.axis) <
      physicalTrimmingRadius u.period b} = _
  rw [htrace, hper, actual_simple_subcollar_area Gamma (primitiveLoop Gamma u) hsimple
    (primitiveLift Gamma u) (fun _ => rfl) gamma (primitiveLift_endpoints Gamma u) hgamma _ hw']
  rw [show 2 * translationLength gamma * Real.sinh
      (physicalTrimmingRadius (translationLength gamma) b) =
      2 * (translationLength gamma * Real.sinh
        (physicalTrimmingRadius (translationLength gamma) b)) by ring,
    physical_trimmed_half_area_eq _ b (translationLength_pos gamma hgamma)]
  · rw [← hper]
    rfl
  · rw [← hper]
    exact hb.le

end WP.V5.Stage1.FermiCollar
