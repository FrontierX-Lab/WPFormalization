import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeRawTerminalPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPRootPeriodGauge
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPMarkedWordLifts

/-! A continuous marked deformation preserving the original parabolic
peripherals is locally the exact original strict finite shape in its two-cusp gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology
open Filter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Local.BorderedSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding SideDevelopment OriginLevelDictionary

/-- The exact underlying period word in the original free terminal alphabet. -/
def actualFiniteWPFullTerminalPeriod (s : Shape) : FreeGroup (LeafIndex s) :=
  actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())

private theorem actual_original_period_width_ne_zero {s : Shape} (y : Coordinates s)
    (hy : StrictAdmissible 0 s y) [Fintype (Vertex (.inl ⟨s, y⟩))] :
    finiteOriginScale ⟨s, y⟩ * finiteOriginRawRootFrameSL ⟨⟨s, y⟩, hy⟩ 1 0 ^ 2 ≠ 0 := by
  let Q := finiteOriginRawRootFrameSL ⟨⟨s, y⟩, hy⟩
  have hQ : Q 0 0 = 0 := by
    unfold Q finiteOriginRawRootFrameSL
    simp [Matrix.SpecialLinearGroup.coe_mul,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,
      WP.Geometry.HyperbolicCollar.diagonal_val]
  have hc : Q 1 0 ≠ 0 := by
    intro h
    have hd := Q.det_coe
    rw [Matrix.det_fin_two,hQ,h,zero_mul,mul_zero,sub_zero] at hd
    norm_num at hd
  exact mul_ne_zero (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩).ne' (pow_ne_zero _ hc)

private theorem actual_finite_wp_full_period_signed (s : Shape)
    (B : FreeGroup (LeafIndex s) →* SL(2, ℝ)) (p : Bool) :
    (if p then B (actualFiniteWPFullTerminalPeriod s) else
      -B (actualFiniteWPFullTerminalPeriod s)) =
      B (actualFiniteShapePrefixWord s) *
        (if p then B (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s))) else
          -B (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))) *
            B (FreeGroup.of (.inl ())) := by
  cases p <;> simp [actualFiniteWPFullTerminalPeriod,actual_finite_shape_terminal_word_eq_prefix,
    map_mul,mul_neg,neg_mul]

set_option maxHeartbeats 1000000 in
-- The period, lift and two normalization frames share the exact original free carrier.
/-- Continuous nearby marked representations with their original named cusp
words are actual finite strict shapes. The identification preserves every
original word up to one continuous basepoint-normalized plane conjugacy. -/
theorem exists_actual_finite_wp_marked_path_realization {X : Type*} [TopologicalSpace X]
    {s : Shape} (y : Coordinates s) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, y⟩))] (R : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (x : X) (rho : X → FreeGroup (LeafIndex s) →* PSL2)
    (hContinuous : ∀ j : LeafIndex s, ContinuousAt (fun t => rho t (FreeGroup.of j)) x)
    (hPar : ∀ᶠ t in 𝓝 x, (∀ j : LeafIndex s, IsParabolicPSL (rho t (FreeGroup.of j))) ∧
      IsParabolicPSL (rho t (actualFiniteWPFullTerminalPeriod s)))
    (hBase : ∀ j : LeafIndex s, rho x (FreeGroup.of j) =
      project (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y)
        (FreeGroup.of j))) :
    ∃ (z : X → Coordinates s) (Q : X → SL(2, ℝ)),
      z x = bcFiniteForestLogLambdaRatios s y ∧ Q x = 1 ∧ ContinuousAt z x ∧ ContinuousAt Q x ∧
      ∀ᶠ t in 𝓝 x, (∃ a : Coordinates s, StrictAdmissible 0 s a ∧
        bcFiniteForestLogLambdaRatios s a = z t) ∧
        ∀ w, (project (Q t))⁻¹ * rho t w * project (Q t) =
          project (actualFiniteShapeRelativeWordSL s (z t) w) := by
  let Z := bcFiniteForestLogLambdaRatios s y
  let H := actualFiniteWPRawTerminalReadout s
  let W := actualFiniteWPFullTerminalPeriod s
  obtain ⟨p,G,hG,hDG,hSign,hNear⟩ :=
    exists_eventually_actual_finite_wp_normalized_representation_realized y hy R
  obtain ⟨B,hBC,hB,hBP⟩ := exists_actual_finite_wp_continuous_word_lifts s Z x rho hContinuous
    (hPar.mono fun _ h => h.1) hBase
  let A (t : X) := B t (FreeGroup.of (.inl ()))
  let D (t : X) := if p then B t W else -B t W
  have hAx : A x = leafTranslationSL := (hB _).trans (actual_finite_shape_relative_root_sl s Z)
  obtain ⟨p₀,hPeriod⟩ := actual_finite_shape_original_terminal_relation y hy R.val
  have hTr := actual_finite_wp_terminal_period_trace_eq Z p₀ _ hPeriod
  have hp : p₀ = p := by
    change 0 < actualFiniteWPTerminalPeriodTrace s Z ↔ p = true at hSign
    rw [hTr] at hSign
    cases p₀ <;> cases p <;> simp_all
    linarith
  subst p₀
  let c := finiteOriginScale ⟨s, y⟩ * finiteOriginRawRootFrameSL ⟨⟨s, y⟩, hy⟩ 1 0 ^ 2
  have hDx : D x = actualFiniteWPLowerUnipotent c := by
    rw [show D x = _ from actual_finite_wp_full_period_signed s (B x) p]
    simp only [hB,actual_finite_shape_relative_root_sl]
    exact hPeriod
  have hAc : ContinuousAt A x := hBC _
  have hDc : ContinuousAt D x := by
    cases p
    · have hNeg : Continuous (fun M : SL(2, ℝ) => -M) := by
        apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
        change Continuous (fun M : SL(2, ℝ) => ((-M) : SL(2, ℝ)).val)
        exact ((continuous_subtype_val : Continuous (fun M : SL(2, ℝ) => M.val)).neg).congr
          (fun M => (Matrix.SpecialLinearGroup.coe_neg M).symm)
      simpa only [D,Bool.false_eq_true,ite_false] using hNeg.continuousAt.comp' (hBC W)
    · simpa only [D,ite_true] using hBC W
  have hAd : 0 < A x 0 1 := by rw [hAx]; norm_num [leafTranslationSL]
  let M (t : X) := actualFiniteWPRootUnitGauge (A t)
  let C (t : X) := (M t)⁻¹ * D t * M t
  have hCx : C x = actualFiniteWPLowerUnipotent c := by
    simp only [C,M,hAx,hDx,actual_finite_wp_root_unit_gauge_at_fold,inv_one,one_mul,mul_one]
  have hCt : C x 1 0 ≠ 0 := by
    rw [hCx]
    change c ≠ 0
    simpa only [c] using actual_original_period_width_ne_zero y hy
  let Q (t : X) := actualFiniteWPRootPeriodGauge (A t) (D t)
  have hQc : ContinuousAt Q x := continuousAt_actual_finite_wp_root_period_gauge hAc hDc hAd hCt
  have hQx : Q x = 1 := by
    rw [show Q x = actualFiniteWPRootPeriodGauge (A x) (D x) from rfl,hAx,hDx,
      actual_finite_wp_root_period_gauge_at_base]
  let B' (t : X) : FreeGroup (LeafIndex s) →* SL(2, ℝ) :=
    (MulAut.conj (Q t)⁻¹).toMonoidHom.comp (B t)
  have hB' (t : X) (w : FreeGroup (LeafIndex s)) :
      B' t w = (Q t)⁻¹ * B t w * Q t := by
    simp [B']
  have hB'x (w : FreeGroup (LeafIndex s)) :
      B' x w = actualFiniteShapeRelativeWordSL s Z w := by simp [hB',hQx,hB]
  have hB'c (w : FreeGroup (LeafIndex s)) : ContinuousAt (fun t => B' t w) x := by
    simp only [hB']
    exact (hQc.inv.mul (hBC w)).mul hQc
  let u (t : X) : ActualFiniteWPRawTerminalCoordinates s := fun j =>
    actualFiniteWPTerminalCoordinates (B' t (FreeGroup.of (.inr j.val)))
  have hux : u x = H Z := by
    funext j
    simp only [u,hB'x,H,actualFiniteWPRawTerminalReadout]
  have hNegBase (j : ActualFiniteWPFreeTerminal s) : B' x (FreeGroup.of (.inr j.val)) 1 0 < 0 := by
    rw [hB'x]
    exact actual_finite_shape_terminal_lower_entry_neg y hy R j.val
  have hEntry (w : FreeGroup (LeafIndex s)) (i j : Fin 2) :
      ContinuousAt (fun t => B' t w i j) x := by
    have h : Continuous (fun v : SL(2, ℝ) => v i j) := by fun_prop
    exact h.continuousAt.comp' (hB'c w)
  have huc : ContinuousAt u x := by
    apply continuousAt_pi.mpr
    intro j
    let w : FreeGroup (LeafIndex s) := FreeGroup.of (.inr j.val)
    exact (((hEntry w 0 0).sub continuousAt_const).div (hEntry w 1 0) (hNegBase j).ne).prodMk
      ((Real.continuousAt_log (neg_pos.mpr (hNegBase j)).ne').comp'
        (f := fun t => -(B' t w 1 0)) ((hEntry w 1 0).neg))
  have hGT : ContinuousAt G (u x) := by
    rw [hux]
    exact hDG.continuousAt
  refine ⟨G ∘ u,Q,?_,hQx,hGT.comp huc,hQc,?_⟩
  · change G (u x) = Z
    rw [hux]
    exact hG
  have huT : Tendsto u (𝓝 x) (𝓝 (H Z)) := by rw [←hux]; exact huc
  have hNeg : ∀ᶠ t in 𝓝 x, ∀ j : ActualFiniteWPFreeTerminal s,
      B' t (FreeGroup.of (.inr j.val)) 1 0 < 0 := by
    exact Filter.eventually_all.mpr fun j =>
      (hEntry (FreeGroup.of (.inr j.val)) 1 0).eventually_lt continuousAt_const (hNegBase j)
  have hApos : ∀ᶠ t in 𝓝 x, 0 < A t 0 1 := by
    have h : Continuous (fun v : SL(2, ℝ) => v 0 1) := by fun_prop
    exact continuousAt_const.eventually_lt (h.continuousAt.comp' hAc) hAd
  have hDpos : ∀ᶠ t in 𝓝 x, 0 < Matrix.trace (D t).val := by
    have h : Continuous fun v : SL(2, ℝ) => Matrix.trace v.val :=
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.matrix_trace
    apply continuousAt_const.eventually_lt (h.continuousAt.comp' hDc)
    rw [hDx]
    norm_num [actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have hCnear : ∀ᶠ t in 𝓝 x, C t 1 0 ≠ 0 := by
    have hMc : ContinuousAt M x := (continuousAt_actual_finite_wp_root_unit_gauge hAd).comp' hAc
    have h : Continuous (fun v : SL(2, ℝ) => v 1 0) := by fun_prop
    exact (h.continuousAt.comp' ((hMc.inv.mul hDc).mul hMc)).tendsto.eventually_ne hCt
  filter_upwards [huT.eventually hNear,hBP,hPar,hNeg,hApos,hDpos,hCnear] with t ht hb hp hn ha hd hc
  obtain ⟨a,has,haz,hAll⟩ := ht
  refine ⟨⟨a,has,haz⟩,?_⟩
  have hDtrace : Matrix.trace (D t).val = 2 := by
    have he : project (D t) = rho t W := by
      cases p
      · simp only [D,Bool.false_eq_true,ite_false]
        exact (projective_class_neg_eq _).trans (hb.1 W)
      · exact hb.1 W
    have htAbs := (isParabolicPSL_iff_originalAbsoluteTrace (rho t W)).mp hp.2 |>.2
    rw [←he] at htAbs
    change originalAbsoluteTrace (QuotientGroup.mk (D t : SL(2, ℝ))) = 2 at htAbs
    rwa [originalAbsoluteTrace_project,abs_of_pos hd] at htAbs
  have hRoot : B' t (FreeGroup.of (.inl ())) = leafTranslationSL := by
    rw [hB']
    exact actual_finite_wp_root_period_gauge_root (A t) (D t) (hb.2 (.inl ())) ha
  have hTrace (j : LeafIndex s) : Matrix.trace (B' t (FreeGroup.of j)).val = 2 := by
    rw [hB',show (Q t)⁻¹ * B t (FreeGroup.of j) * Q t =
      (Q t)⁻¹ * B t (FreeGroup.of j) * ((Q t)⁻¹)⁻¹ by rw [inv_inv],
      WP.Geometry.HyperbolicModel.Axial.trace_conjugate,hb.2]
  have hI (j : ActualFiniteWPFreeTerminal s) :
      B' t (FreeGroup.of (.inr j.val)) = actualFiniteWPTerminalMatrix (u t j) :=
    (actual_finite_wp_terminal_matrix_coordinates _ (hTrace (.inr j.val)) (hn j)).symm
  have hP := actual_finite_wp_root_period_gauge_period (A t) (D t) hDtrace hc
  have hPD : (if p then B' t W else -B' t W) = (Q t)⁻¹ * D t * Q t := by
    cases p <;> simp [hB',D,mul_neg,neg_mul]
  have hPR := (actual_finite_wp_full_period_signed s (B' t) p).symm.trans (hPD.trans hP)
  rw [hRoot] at hPR
  intro w
  have hO := hAll (B' t) (C t 1 0) hRoot hI (hTrace _) hPR w
  have he := congrArg project hO
  simpa only [hB',map_mul,map_inv,hb.1,Function.comp_apply] using he

end WP.V5.Brownian.BC.FiniteForestGeometry
