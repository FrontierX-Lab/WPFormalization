import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea
import Papers.WP.Proof.Local.FrameRight.SurfaceLaw
import Papers.WP.Proof.Local.Joint.FrameBase
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic

/-! The original area-and-angle root charges a finite family of genuine
nearby waist fibres by its actual cardinality times the tube area bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.SurfaceRooting
open WP.V5.Local.FrameRight WP.V5.Local.ParabolicMean WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.V5.Stage1
open WP.External WP.External.HyperbolicPacking

/-- The original conditional frame law, on one surface, counts a waist
once in its genuine ambient closed root fibre. -/
theorem surfaceFrameLaw_waist_fibre_area_le
    (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (E : Set SurfaceGroup) (hE : MeasurableSet E)
    (S : Finset (Classes.Primitive l.group)) (R L : ℝ) (hR : 0 ≤ R)
    (hL : ∀ c ∈ S, Classes.length l.group c ≤ L)
    (hSupport : let := nativeMetric Γ.val
      ∀ f : FrameBundle Γ.val, readFrameSurface Γ.val f ∈ E →
        ∃ c ∈ S, infDist (frameBase Γ.val f)
          (nativeLiftIsometry Γ.val l '' Classes.trace l.group c) ≤ R) :
    surfaceFrameLaw Γ E ≤
      ((area Γ.val univ)⁻¹ * ENNReal.ofReal (2 * L * Real.sinh R)) * (S.card : ℝ≥0∞) := by
  let := nativeMetric Γ.val
  let V (c : ↥S) := {p : OrbitSurface Γ.val |
    infDist p (nativeLiftIsometry Γ.val l '' Classes.trace l.group c.val) ≤ R}
  let U := ⋃ c : ↥S, V c
  have hV (c : ↥S) : MeasurableSet (V c) :=
    (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion hV
  have hSubset : readFrameSurface Γ.val ⁻¹' E ⊆ frameBase Γ.val ⁻¹' U := by
    intro f hf
    obtain ⟨c,hc,hNear⟩ := hSupport f hf
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hNear⟩
  have hArea : area Γ.val U ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (2 * L * Real.sinh R) := by
    calc
      _ ≤ ∑ c : ↥S, area Γ.val (V c) := measure_iUnion_fintype_le (area Γ.val) V
      _ ≤ ∑ _ : ↥S, ENNReal.ofReal (2 * L * Real.sinh R) := by
        apply Finset.sum_le_sum
        intro c _
        exact (original_root_fibre_waist_area_le Γ.val l c.val R).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL c.val c.property) (by norm_num))
            (Real.sinh_nonneg_iff.mpr hR)))
      _ = _ := by simp
  rw [surfaceFrameLaw_eq_frame_read, Measure.map_apply (measurable_readFrameSurface Γ.val) hE]
  refine (measure_mono hSubset).trans ?_
  rw [← Measure.map_apply (measurable_frameBase Γ.val) hU, frameBase_map_normalized,
    areaRootLaw, Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ (area Γ.val univ)⁻¹ * ((S.card : ℝ≥0∞) * ENNReal.ofReal (2 * L * Real.sinh R)) := by
      gcongr
    _ = _ := by ac_rfl

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {B₀ : AmbientRealization H}
  {hComplete : CompleteAmbient B₀}

/-- The original area-rooted WP probability of the event is at most the
mean actual number of candidate waists times the printed root-fibre area
and divided by the original Gauss--Bonnet area. -/
theorem surfaceRootedWPLaw_waist_fibre_area_le_of_count_majorant
    (B : SourceBundle B₀ hComplete) (g n : ℕ) (hs : WP.Stable g n)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (Deck (B.group g n hs X)))
    [∀ X, DiscreteTopology (l X).group] [∀ X, IsCancelSMul (l X).group ℍ]
    (E : Set SurfaceGroup) (hE : MeasurableSet E)
    (S : ∀ X : G.Moduli g n (fun _ => 0), Finset (Classes.Primitive (l X).group))
    (R L : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hLen : ∀ X c, c ∈ S X → Classes.length (l X).group c ≤ L)
    (count : G.Moduli g n (fun _ => 0) → ℝ)
    (hCount : Integrable count (wpProbability G g n))
    (hCard : ∀ X, ((S X).card : ℝ) ≤ count X)
    (hSupport : ∀ X, let := nativeMetric (B.group g n hs X)
      ∀ f : FrameBundle (B.group g n hs X), readFrameSurface (B.group g n hs X) f ∈ E →
        ∃ c ∈ S X, infDist (frameBase (B.group g n hs X) f)
          (nativeLiftIsometry (B.group g n hs X) (l X) '' Classes.trace (l X).group c) ≤ R) :
    (surfaceRootedWPLaw B g n hs E).toReal ≤
      2 * L * Real.sinh R * (∫ X, count X ∂wpProbability G g n) / physicalArea g n := by
  let μ := wpProbability G g n
  let a := ENNReal.ofReal (physicalArea g n)
  let k := ENNReal.ofReal (2 * L * Real.sinh R)
  have ha : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (physicalArea_pos g n hs)
  have hNN (X : G.Moduli g n (fun _ => 0)) : 0 ≤ count X :=
    (Nat.cast_nonneg _).trans (hCard X)
  have hNum : ∫⁻ X, ENNReal.ofReal (count X) ∂μ =
      ENNReal.ofReal (∫ X, count X ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hCount (Filter.Eventually.of_forall hNN)).symm
  have hLin : surfaceRootedWPLaw B g n hs E ≤
      (a⁻¹ * k) * ENNReal.ofReal (∫ X, count X ∂μ) := by
    rw [surfaceRootedWPLaw, Measure.bind_apply hE (measurable_sourceSurfaceLaw B g n hs).aemeasurable,
      ← hNum, ← lintegral_const_mul'' _ hCount.aemeasurable.ennreal_ofReal]
    apply lintegral_mono
    intro X
    have h := surfaceFrameLaw_waist_fibre_area_le (B.cofiniteGroup g n hs X) (l X)
      E hE (S X) R L hR (hLen X) (hSupport X)
    change surfaceFrameLaw (B.cofiniteGroup g n hs X) E ≤
      (a⁻¹ * k) * ENNReal.ofReal (count X)
    rw [show area (B.cofiniteGroup g n hs X).val univ = a from B.actualArea g n hs X] at h
    refine h.trans ?_
    rw [← ENNReal.ofReal_natCast]
    gcongr
    exact hCard X
  have hf : (a⁻¹ * k) * ENNReal.ofReal (∫ X, count X ∂μ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  calc
    _ ≤ ((a⁻¹ * k) * ENNReal.ofReal (∫ X, count X ∂μ)).toReal :=
      ENNReal.toReal_mono hf hLin
    _ = _ := by
      have hNonneg : 0 ≤ ∫ X, count X ∂μ := integral_nonneg hNN
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (physicalArea_pos g n hs).le, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal hNonneg]
      ring

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
