import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceRootFibreArea

/-! Integrate a finite family of actual waist incidences with the original
physical tube factor, retaining multiplicities in the count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.SurfaceRooting
open WP.V5.Local.FrameRight WP.V5.Local.ParabolicMean WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.V5.Stage1
open WP.External WP.External.HyperbolicPacking

/-- The counted physical radius-r waist fibre on the actual original quotient. -/
def originalClosedWaistFibre (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (r : ℝ) (c : Classes.Primitive l.group) : Set (OrbitSurface Γ) := by
  letI := nativeMetric Γ
  exact {x | infDist x (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ r}

private theorem measurableSet_originalClosedWaistFibre (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (r : ℝ) (c : Classes.Primitive l.group) : MeasurableSet (originalClosedWaistFibre Γ l r c) := by
  let := nativeMetric Γ
  exact (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet

/-- The exact counts keep all simple waist incidences, with each candidate
weighted by the area of its genuine closed tube. -/
theorem surfaceFrameLaw_waist_count_fibre_area_le
    (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (N : SurfaceGroup → ℝ≥0∞) (hN : Measurable N)
    (S : Finset (Classes.Primitive l.group)) (r L : ℝ) (hr : 0 ≤ r)
    (hL : ∀ c ∈ S, Classes.length l.group c ≤ L)
    (hSupport : ∀ f : FrameBundle Γ.val, N (readFrameSurface Γ.val f) ≤
      ∑ c ∈ S, (originalClosedWaistFibre Γ.val l r c).indicator (fun _ => (1 : ℝ≥0∞)) (frameBase Γ.val f)) :
    (∫⁻ Δ, N Δ ∂surfaceFrameLaw Γ) ≤
      ((area Γ.val univ)⁻¹ * ENNReal.ofReal (2 * L * Real.sinh r)) * (S.card : ℝ≥0∞) := by
  let Q (c : Classes.Primitive l.group) := originalClosedWaistFibre Γ.val l r c
  let V (q : OrbitSurface Γ.val) := ∑ c ∈ S, (Q c).indicator (fun _ => (1 : ℝ≥0∞)) q
  have hQ (c : Classes.Primitive l.group) : MeasurableSet (Q c) :=
    measurableSet_originalClosedWaistFibre Γ.val l r c
  have hV : Measurable V := Finset.measurable_sum _ (fun c _ => measurable_const.indicator (hQ c))
  have hLocal : (∫⁻ q, V q ∂area Γ.val) ≤
      ENNReal.ofReal (2 * L * Real.sinh r) * (S.card : ℝ≥0∞) := by
    unfold V
    rw [lintegral_finsetSum S (fun c _ => measurable_const.indicator (hQ c))]
    calc
      _ ≤ ∑ _ ∈ S, ENNReal.ofReal (2 * L * Real.sinh r) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [lintegral_indicator_fun_one (hQ c)]
        exact (original_root_fibre_waist_area_le Γ.val l c r).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hL c hc) (by norm_num))
            (Real.sinh_nonneg_iff.mpr hr)))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [surfaceFrameLaw_eq_frame_read, lintegral_map hN (measurable_readFrameSurface Γ.val)]
  refine (lintegral_mono hSupport).trans ?_
  rw [←lintegral_map hV (measurable_frameBase Γ.val),frameBase_map_normalized,
    areaRootLaw,lintegral_smul_measure,smul_eq_mul]
  calc
    _ ≤ (area Γ.val univ)⁻¹ * (ENNReal.ofReal (2 * L * Real.sinh r) * (S.card : ℝ≥0∞)) := by
      gcongr
    _ = _ := (mul_assoc _ _ _).symm

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The original WP mean of the actual root count stays bounded by the
normalized unrooted candidate intensity times the printed tube area. -/
theorem surfaceRootedWPLaw_waist_count_fibre_area_le_of_count_majorant
    (B : SourceBundle A hc) (g n : ℕ) (hs : WP.Stable g n)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (Deck (B.group g n hs X)))
    [∀ X, DiscreteTopology (l X).group] [∀ X, IsCancelSMul (l X).group ℍ]
    (N : SurfaceGroup → ℝ≥0∞) (hN : Measurable N)
    (S : ∀ X : G.Moduli g n (fun _ => 0), Finset (Classes.Primitive (l X).group))
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hLen : ∀ X c, c ∈ S X → Classes.length (l X).group c ≤ L)
    (count : G.Moduli g n (fun _ => 0) → ℝ)
    (hCount : Integrable count (wpProbability G g n))
    (hCard : ∀ X, ((S X).card : ℝ) ≤ count X)
    (hSupport : ∀ X (f : FrameBundle (B.group g n hs X)), N (readFrameSurface (B.group g n hs X) f) ≤
      ∑ c ∈ S X, (originalClosedWaistFibre (B.group g n hs X) (l X) r c).indicator
        (fun _ => (1 : ℝ≥0∞)) (frameBase (B.group g n hs X) f)) :
    (∫⁻ Δ, N Δ ∂surfaceRootedWPLaw B g n hs) ≤
      ENNReal.ofReal (2 * L * Real.sinh r * (∫ X, count X ∂wpProbability G g n) / physicalArea g n) := by
  let μ := wpProbability G g n
  let a := ENNReal.ofReal (physicalArea g n)
  let k := ENNReal.ofReal (2 * L * Real.sinh r)
  have hNN (X : G.Moduli g n (fun _ => 0)) : 0 ≤ count X :=
    (Nat.cast_nonneg _).trans (hCard X)
  have hNum : ∫⁻ X, ENNReal.ofReal (count X) ∂μ =
      ENNReal.ofReal (∫ X, count X ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hCount (Filter.Eventually.of_forall hNN)).symm
  have hLin : (∫⁻ Δ, N Δ ∂surfaceRootedWPLaw B g n hs) ≤
      (a⁻¹ * k) * ENNReal.ofReal (∫ X, count X ∂μ) := by
    rw [surfaceRootedWPLaw, Measure.lintegral_bind (measurable_sourceSurfaceLaw B g n hs).aemeasurable hN.aemeasurable,
      ← hNum, ← lintegral_const_mul'' _ hCount.aemeasurable.ennreal_ofReal]
    apply lintegral_mono
    intro X
    have h := surfaceFrameLaw_waist_count_fibre_area_le (B.cofiniteGroup g n hs X) (l X)
      N hN (S X) r L hr (hLen X) (hSupport X)
    change (∫⁻ Δ, N Δ ∂surfaceFrameLaw (B.cofiniteGroup g n hs X)) ≤
      (a⁻¹ * k) * ENNReal.ofReal (count X)
    rw [show area (B.cofiniteGroup g n hs X).val univ = a from B.actualArea g n hs X] at h
    refine h.trans ?_
    rw [← ENNReal.ofReal_natCast]
    gcongr
    exact hCard X
  have hk : 0 ≤ 2 * L * Real.sinh r := mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hr)
  calc
    _ ≤ (a⁻¹ * k) * ENNReal.ofReal (∫ X, count X ∂μ) := hLin
    _ = k * ENNReal.ofReal (∫ X, count X ∂μ) * a⁻¹ := by ac_rfl
    _ = _ := by
      dsimp only [k,a,μ]
      rw [←ENNReal.ofReal_mul hk,←div_eq_mul_inv,ENNReal.ofReal_div_of_pos (physicalArea_pos g n hs)]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
