import Papers.WP.Proof.Geometry.ActualFilledNormal.OldFactorBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.UpstairsCurveLength
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCurveChange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Borel costs for actual lifted polygonal path competitors. These paths
stay in the original upper half-plane; their physical lengths use the same
modified tensor as the filled distance. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.DeckPathBorel
open WP.V5.Stage1 WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal

private theorem flatSegment_im_pos (z w : ℍ) (t : ℝ) :
    0 < (flatSegment (z : ℂ) (w : ℂ) t).im := by
  have hEq : (flatSegment (z : ℂ) (w : ℂ) t).im =
      (1-Real.smoothTransition t)*z.im + Real.smoothTransition t*w.im := by
    simp only [flatSegment,Complex.add_im,Complex.smul_im,Complex.sub_im,UpperHalfPlane.coe_im]
    ring
  rw [hEq]
  by_cases h : Real.smoothTransition t < 1
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr h) z.im_pos)
      (mul_nonneg (Real.smoothTransition.nonneg t) w.im_pos.le)
  · rw [le_antisymm (Real.smoothTransition.le_one t) (le_of_not_gt h)]
    simpa using w.im_pos

private def upperSegment (z w : ℍ) (t : ℝ) : ℍ :=
  ⟨flatSegment (z : ℂ) (w : ℂ) t,flatSegment_im_pos z w t⟩

private theorem continuous_upperSegment :
    Continuous (fun p : (ℍ × ℍ) × ℝ => upperSegment p.1.1 p.1.2 p.2) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : (ℍ × ℍ) × ℝ => flatSegment (p.1.1 : ℂ) (p.1.2 : ℂ) p.2)
  have hTrans : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold flatSegment
  exact (UpperHalfPlane.continuous_coe.comp continuous_fst.fst).add
    ((hTrans.continuous.comp continuous_snd).smul
      ((UpperHalfPlane.continuous_coe.comp continuous_fst.snd).sub
        (UpperHalfPlane.continuous_coe.comp continuous_fst.fst)))

private theorem measurable_upperSegment_family {A : Type*} [MeasurableSpace A]
    {z w : A → ℍ} {t : A → ℝ} (hz : Measurable z) (hw : Measurable w) (ht : Measurable t) :
    Measurable (fun a => upperSegment (z a) (w a) (t a)) := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  change Measurable (fun a => flatSegment (z a : ℂ) (w a : ℂ) (t a))
  have hTrans : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  unfold flatSegment
  exact (UpperHalfPlane.measurable_coe.comp hz).add
    ((hTrans.continuous.measurable.comp ht).smul
      ((UpperHalfPlane.measurable_coe.comp hw).sub (UpperHalfPlane.measurable_coe.comp hz)))

section Chord

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The physical length of a straight coordinate segment in the actual
lifted old surface, with a global smooth endpoint parameterization. -/
def groupUpstairsChord (z w : ℍ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    (Real.sqrt (groupModifiedOldFactor Γ (OrbitSurface.projection Γ (upperSegment z w t))) /
      (upperSegment z w t).im * (deriv Real.smoothTransition t * ‖(w : ℂ) - (z : ℂ)‖))

/-- For each actual original group, moving either old representative changes
the integrated physical segment length continuously. -/
theorem continuous_groupUpstairsChord : Continuous (fun p : ℍ × ℍ => groupUpstairsChord Γ p.1 p.2) := by
  let p (q : (ℍ × ℍ) × ℝ) := upperSegment q.1.1 q.1.2 q.2
  let k (q : (ℍ × ℍ) × ℝ) :=
    Real.sqrt (groupModifiedOldFactor Γ (OrbitSurface.projection Γ (p q))) / (p q).im *
      (deriv Real.smoothTransition q.2 * ‖(q.1.2 : ℂ) - (q.1.1 : ℂ)‖)
  have hTrans : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hCoeff := (groupModifiedOldFactor_smooth Γ).continuous.comp
    ((OrbitSurface.continuous_projection Γ).comp continuous_upperSegment)
  have hDiff := hTrans.continuous_deriv_one.comp (continuous_snd : Continuous (Prod.snd : (ℍ × ℍ) × ℝ → ℝ))
  have hNorm := ((UpperHalfPlane.continuous_coe.comp
    (continuous_fst.snd : Continuous (fun q : (ℍ × ℍ) × ℝ => q.1.2))).sub
      (UpperHalfPlane.continuous_coe.comp continuous_fst.fst)).norm
  have hK : Continuous k := (Real.continuous_sqrt.comp hCoeff |>.div
    (UpperHalfPlane.continuous_im.comp continuous_upperSegment) (fun q => (p q).im_pos.ne')).mul
      (hDiff.mul hNorm)
  have hInt : Continuous (fun q : ℍ × ℍ => ∫ t in Icc (0 : ℝ) 1, k (q,t)) :=
    continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (0 : ℝ) 1)
      (f := fun q t => k (q,t)) hK isCompact_Icc
  convert ENNReal.continuous_ofReal.comp hInt using 1
  funext q
  have hSlice : Continuous (fun t : ℝ => k (q,t)) :=
    hK.comp (continuous_const.prodMk continuous_id)
  refine (ofReal_integral_eq_lintegral_ofReal hSlice.integrableOn_Icc ?_).symm
  exact Filter.Eventually.of_forall (fun t => mul_nonneg
    (div_nonneg (Real.sqrt_nonneg _) (p (q,t)).im_pos.le)
    (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (norm_nonneg _)))

/-- The Borel physical segment cost is the exact old conformal line integral. -/
theorem groupUpstairsChord_eq_weighted_flat_length (z w : ℍ) :
    groupUpstairsChord Γ z w =
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (groupOldWeight Γ (flatSegment (z : ℂ) (w : ℂ) t)) *
          ‖fderiv ℝ (flatSegment (z : ℂ) (w : ℂ)) t 1‖) := by
  symm
  unfold groupUpstairsChord
  apply lintegral_congr
  intro t
  rw [show flatSegment (z : ℂ) (w : ℂ) t = (upperSegment z w t : ℂ) from rfl]
  have hWeight : groupOldWeight Γ (upperSegment z w t : ℂ) =
      groupModifiedOldFactor Γ (OrbitSurface.projection Γ (upperSegment z w t)) /
        (upperSegment z w t).im^2 := by
    change groupModifiedOldFactor Γ (OrbitSurface.projection Γ
      (UpperHalfPlane.ofComplex (upperSegment z w t : ℂ))) / _ = _
    rw [UpperHalfPlane.ofComplex_apply,UpperHalfPlane.coe_im]
  rw [hWeight,Real.sqrt_div (groupModifiedOldFactor_positive Γ _).le,
    Real.sqrt_sq (UpperHalfPlane.im_pos _).le,flatSegment_speed]

theorem groupUpstairsChord_self (z : ℍ) : groupUpstairsChord Γ z z = 0 := by
  simp [groupUpstairsChord]

theorem groupUpstairsChord_ne_top (z w : ℍ) : groupUpstairsChord Γ z w ≠ ⊤ := by
  let α := flatSegment (z : ℂ) (w : ℂ)
  have hC := flatSegment_c1 (z : ℂ) (w : ℂ)
  have hu := flatSegment_im_pos z w
  rw [groupUpstairsChord_eq_weighted_flat_length,← group_old_projection_curve_length Γ α hC hu,
    group_curveLength_eq_integral Γ _ (group_old_projection_curve_c1 Γ α hC hu)]
  exact ENNReal.ofReal_ne_top

/-- A uniform bound on the exact length density along one flat chord
bounds its physical cost by that bound times Euclidean length. -/
theorem groupUpstairsChord_le_of_sqrt_bound (z w : ℍ) (L : ℝ) (hL : 0 ≤ L)
    (hWeight : ∀ t, Real.sqrt (groupOldWeight Γ (flatSegment (z : ℂ) (w : ℂ) t)) ≤ L) :
    groupUpstairsChord Γ z w ≤ ENNReal.ofReal (L*‖(w : ℂ)-(z : ℂ)‖) := by
  rw [groupUpstairsChord_eq_weighted_flat_length,ENNReal.ofReal_mul hL,
    ← flatSegment_length,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  change ENNReal.ofReal (Real.sqrt (groupOldWeight Γ (flatSegment (z : ℂ) (w : ℂ) t)) *
      ‖fderiv ℝ (flatSegment (z : ℂ) (w : ℂ)) t 1‖) ≤
    ENNReal.ofReal L * ENNReal.ofReal ‖fderiv ℝ (flatSegment (z : ℂ) (w : ℂ)) t 1‖
  rw [← ENNReal.ofReal_mul hL]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hWeight t) (norm_nonneg _))

/-- Each segment bounds the genuine filled distance between its projected
endpoints, even when the path traverses multiple old charts. -/
theorem group_intrinsicEDist_le_upstairsChord (z w : ℍ) :
    intrinsicEDist (groupActualWeight Γ) (oldPoint Γ (OrbitSurface.projection Γ z))
      (oldPoint Γ (OrbitSurface.projection Γ w)) ≤ groupUpstairsChord Γ z w := by
  let α := flatSegment (z : ℂ) (w : ℂ)
  have hLength := group_intrinsicEDist_le_old_projection_integral Γ α
    (flatSegment_c1 _ _) (flatSegment_im_pos z w)
  have hz : groupOldProjection Γ (α 0) = oldPoint Γ (OrbitSurface.projection Γ z) := by
    simp only [α,flatSegment_zero,groupOldProjection,UpperHalfPlane.ofComplex_apply]
  have hw : groupOldProjection Γ (α 1) = oldPoint Γ (OrbitSurface.projection Γ w) := by
    simp only [α,flatSegment_one,groupOldProjection,UpperHalfPlane.ofComplex_apply]
  rw [hz,hw] at hLength
  exact hLength.trans_eq (groupUpstairsChord_eq_weighted_flat_length Γ z w).symm

/-- Physical length of the finite polygon with the given intermediate vertices. -/
def groupUpstairsPolygon (z : ℍ) (ws : List ℍ) (w : ℍ) : ℝ≥0∞ :=
  match ws with
  | [] => groupUpstairsChord Γ z w
  | u :: us => groupUpstairsChord Γ z u + groupUpstairsPolygon u us w

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_groupUpstairsPolygon_vertices {A : Type*} [TopologicalSpace A]
    (n : ℕ) (v : A → Fin n → ℍ) (hv : ∀ i, Continuous (fun a => v a i))
    (z w : A → ℍ) (hz : Continuous z) (hw : Continuous w) :
    Continuous (fun a => groupUpstairsPolygon Γ (z a) (List.ofFn (v a)) (w a)) := by
  induction n generalizing z with
  | zero =>
    change Continuous (fun a => groupUpstairsChord Γ (z a) (w a))
    change Continuous ((fun q : ℍ × ℍ => groupUpstairsChord Γ q.1 q.2) ∘ fun a => (z a,w a))
    exact (continuous_groupUpstairsChord Γ).comp (hz.prodMk hw)
  | succ n ih =>
    have hc : Continuous (fun a => groupUpstairsChord Γ (z a) (v a 0)) := by
      change Continuous ((fun q : ℍ × ℍ => groupUpstairsChord Γ q.1 q.2) ∘ fun a => (z a,v a 0))
      exact (continuous_groupUpstairsChord Γ).comp (hz.prodMk (hv 0))
    have ht := ih (fun a i => v a i.succ) (fun i => hv i.succ) (fun a => v a 0) (hv 0)
    simp only [List.ofFn_succ,groupUpstairsPolygon]
    exact hc.add ht

/-- Fixing the intermediate vertices to a countable dense list does not
lose any physical polygonal competitor. -/
theorem exists_dense_upstairsPolygon_lt (anchors : ℕ → ℍ) (hDense : DenseRange anchors)
    (z w : ℍ) (ws : List ℍ) {r : ℝ≥0∞} (h : groupUpstairsPolygon Γ z ws w < r) :
    ∃ L : List ℕ, groupUpstairsPolygon Γ z (L.map anchors) w < r := by
  let V : Set (Fin ws.length → ℍ) := {v | groupUpstairsPolygon Γ z (List.ofFn v) w < r}
  have hF := continuous_groupUpstairsPolygon_vertices Γ ws.length id continuous_apply
    (fun _ => z) (fun _ => w) continuous_const continuous_const
  have hV : IsOpen V := isOpen_lt hF continuous_const
  have hVne : V.Nonempty := ⟨ws.get,by simpa only [V,mem_ofPred_eq,List.ofFn_get] using h⟩
  have hD : DenseRange (fun v : Fin ws.length → ℕ => fun i => anchors (v i)) :=
    DenseRange.piMap (fun _ : Fin ws.length => hDense)
  obtain ⟨u,hu⟩ := hD.exists_mem_open hV hVne
  refine ⟨List.ofFn u,?_⟩
  rw [List.map_ofFn]
  exact hu

theorem group_intrinsicEDist_le_upstairsPolygon (z : ℍ) (ws : List ℍ) (w : ℍ) :
    intrinsicEDist (groupActualWeight Γ) (oldPoint Γ (OrbitSurface.projection Γ z))
      (oldPoint Γ (OrbitSurface.projection Γ w)) ≤ groupUpstairsPolygon Γ z ws w := by
  induction ws generalizing z with
  | nil => exact group_intrinsicEDist_le_upstairsChord Γ z w
  | cons u us ih =>
    let : MetricSpace (FilledPoint Γ) := groupMetric Γ
    rw [← groupMetric_edist]
    refine (edist_triangle _ (oldPoint Γ (OrbitSurface.projection Γ u)) _).trans ?_
    exact add_le_add (group_intrinsicEDist_le_upstairsChord Γ z u) (ih u)

end Chord

local instance polygonLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance polygonLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

/-- The physical cost of a lifted straight segment is jointly Borel for
varying original groups and both upper-plane endpoints. -/
theorem measurable_groupUpstairsChord {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (z w : A → ℍ) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun a => groupUpstairsChord (l a).group (z a) (w a)) := by
  let p (q : A × ℝ) := upperSegment (z q.1) (w q.1) q.2
  have hP : Measurable p := measurable_upperSegment_family (hz.comp measurable_fst)
    (hw.comp measurable_fst) measurable_snd
  have hF := measurable_groupModifiedOldFactor_family (G ∘ Prod.fst) (hG.comp measurable_fst)
    (fun q : A × ℝ => l q.1) p hP
  have hIm := UpperHalfPlane.continuous_im.measurable.comp hP
  have hDer : Measurable (fun q : A × ℝ => deriv Real.smoothTransition q.2) :=
    (Real.smoothTransition.contDiff.continuous_deriv_one.measurable.comp measurable_snd)
  have hD : Measurable (fun q : A × ℝ => ‖(w q.1 : ℂ) - (z q.1 : ℂ)‖) :=
    ((UpperHalfPlane.measurable_coe.comp (hw.comp measurable_fst)).sub
      (UpperHalfPlane.measurable_coe.comp (hz.comp measurable_fst))).norm
  have hInt := (((Real.continuous_sqrt.measurable.comp hF).div hIm).mul (hDer.mul hD)).ennreal_ofReal
  exact hInt.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Icc 0 1))

/-- A specified finite polygon with fixed interior vertices is Borel in the
original generator-free group and moving endpoints. -/
theorem measurable_groupUpstairsPolygon {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (ws : List ℍ) (z w : A → ℍ) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun a => groupUpstairsPolygon (l a).group (z a) ws (w a)) := by
  induction ws generalizing z with
  | nil => exact measurable_groupUpstairsChord G hG l z w hz hw
  | cons u us ih =>
    exact (measurable_groupUpstairsChord G hG l z (fun _ => u) hz measurable_const).add
      (ih (fun _ => u) measurable_const)

/-- The infimum over actual terminal deck choices and a countable list of
intermediate old vertices. Identification of this infimum with filled
distance requires approximation through the punctures. -/
def groupCountablePolygonCost (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (anchors : ℕ → ℍ) (z w : ℍ) : ℝ≥0∞ :=
  ⨅ b : Deck Γ, ⨅ L : List ℕ,
    groupUpstairsPolygon l.group z (L.map anchors) ((b : PSL2) • w)

/-- Any actual polygon between these old representatives bounds the
countable infimum, even when it uses arbitrary intermediate lifts. -/
theorem groupCountablePolygonCost_le_upstairsPolygon (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (anchors : ℕ → ℍ) (hDense : DenseRange anchors) (z w : ℍ) (b : Deck Γ) (ws : List ℍ) :
    groupCountablePolygonCost Γ l anchors z w ≤
      groupUpstairsPolygon l.group z ws ((b : PSL2) • w) := by
  by_contra! h
  obtain ⟨L,hL⟩ := exists_dense_upstairsPolygon_lt l.group anchors hDense z ((b : PSL2) • w) ws h
  have hLe : groupCountablePolygonCost Γ l anchors z w ≤
      groupUpstairsPolygon l.group z (L.map anchors) ((b : PSL2) • w) := by
    unfold groupCountablePolygonCost
    exact iInf_le_of_le b (iInf_le _ L)
  exact (not_lt_of_ge hLe) hL

theorem measurable_groupCountablePolygonCost {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (anchors : ℕ → ℍ) (z w : A → ℍ) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun a => groupCountablePolygonCost (G a) (l a) anchors (z a) (w a)) := by
  apply measurable_of_Iio
  intro r
  let f (q : A × PSL2) : ℝ≥0∞ := ⨅ L : List ℕ,
    groupUpstairsPolygon (l q.1).group (z q.1) (L.map anchors) (q.2 • w q.1)
  have hF : Measurable f := Measurable.iInf fun L =>
    measurable_groupUpstairsPolygon (G ∘ Prod.fst) (hG.comp measurable_fst)
      (fun q : A × PSL2 => l q.1) (L.map anchors) (z ∘ Prod.fst)
      (fun q : A × PSL2 => q.2 • w q.1) (hz.comp measurable_fst)
      (measurable_snd.smul (hw.comp measurable_fst))
  have h := measurableSet_exists_deck G hG {q | f q < r} (measurableSet_lt hF measurable_const)
  convert h using 1
  ext a
  change (⨅ b : Deck (G a), f (a,b.val)) < r ↔
    ∃ b, b ∈ (G a).val.group ∧ f (a,b) < r
  rw [iInf_lt_iff]
  exact ⟨fun ⟨b,hb⟩ => ⟨b.val,b.property,hb⟩, fun ⟨b,hb,hlt⟩ => ⟨⟨b,hb⟩,hlt⟩⟩

/-- The countable path cost is an upper bound for the true filled metric on
original old representatives, with all terminal deck endpoints identified. -/
theorem group_intrinsicEDist_le_countablePolygonCost (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (anchors : ℕ → ℍ) (z w : ℍ) :
    intrinsicEDist (groupActualWeight l.group) (oldPoint l.group (OrbitSurface.projection l.group z))
      (oldPoint l.group (OrbitSurface.projection l.group w)) ≤
      groupCountablePolygonCost Γ l anchors z w := by
  apply le_iInf
  intro b
  apply le_iInf
  intro L
  have hp : OrbitSurface.projection l.group ((b : PSL2) • w) = OrbitSurface.projection l.group w := by
    let B := l.equivalence.symm b
    have hb : l.equivalence B = b := l.equivalence.apply_symm_apply _
    rw [← hb,CoherentLift.lift_action]
    exact OrbitSurface.projection_smul l.group B w
  have h := group_intrinsicEDist_le_upstairsPolygon l.group z (L.map anchors) ((b : PSL2) • w)
  rwa [hp] at h

end WP.V5.Spectral.ActualFilledNormal
