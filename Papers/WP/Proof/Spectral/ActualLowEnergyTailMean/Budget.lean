import Papers.WP.Proof.Spectral.ActualFilledLowSpace.Count
import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Classes

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
namespace WP.V5.Spectral.ActualLowMean
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.InverseShort
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Task2.CriticalMoving.Joint
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 (Top:MulticurveTopology.{u,v,w,z} G H) (A:AmbientRealization H)
 (AC:AmbientCurveCompatibility A Top) (B:SourceBundle A AC.complete_domain) (W:ClassicalWPSource B)

abbrev sourceC (g n:ℕ) (hs:Stable g n) (X:G.Moduli g n (fun _=>0)) :=
  (W.typeData g n hs).sourceCusps X

/-- True SAME SL quotient area, transported from the original physical
Gauss--Bonnet area; not defined to equal a genus/cusp expression. -/
lemma original_source_area (g n:ℕ) (hs:Stable g n) (X:G.Moduli g n (fun _=>0)) :
    OrbitSurface.area (sourceLift W g n hs X).group univ=
      ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))) := by
  have h:OrbitSurface.area (sourceLift W g n hs X).group univ=area (B.group g n hs X) univ:=by
    have hm:=(liftForward_measurePreserving (B.group g n hs X) (sourceLift W g n hs X)
      (B.geometry g n hs X)).measure_preimage (s:=univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [Set.preimage_univ] using hm
  exact h.trans (B.actualArea g n hs X)

lemma original_source_short_nonnegative (g n:ℕ) (hs:Stable g n) (X:G.Moduli g n (fun _=>0)) (d:ℝ) :
    0 ≤ shortInverseClassSum (sourceLift W g n hs X).group (source_actual_area_finite W hs X) d := by
  unfold shortInverseClassSum
  exact Finset.sum_nonneg (fun _ _=>one_div_nonneg.mpr (le_of_lt (Classes.length_pos _ _)))

/-- The actual modification uses precisely the CLOSED short cutoff
collarDelta, which lies in the existing ALL-genus actual class dictionary. -/
lemma source_selected_inverse_eq (g n:ℕ) (hs:Stable g n) (X:G.Moduli g n (fun _=>0)) :
    (∑c∈sourceShortClasses (sourceC Top A AC B W g n hs X),
      (Classes.length (sourceLift W g n hs X).group c)⁻¹)=
      shortInverseClassSum (sourceLift W g n hs X).group (source_actual_area_finite W hs X) collarDelta := by
  change (∑c∈ActualSurface.shortClassesOfFiniteArea (sourceLift W g n hs X).group
    (source_actual_area_finite W hs X) collarDelta,(Classes.length (sourceLift W g n hs X).group c)⁻¹)=_
  simp only [shortInverseClassSum,one_div]

lemma source_collarDelta_le_quarter : collarDelta ≤ 1/4 := min_le_right _ _

/-- Same concrete modified area has a genuine original inverse-length
upper envelope. No WP measurability of modified area is assumed. -/
theorem actual_modified_area_source_upper (alpha:ℝ) (g n:ℕ) (hs:Stable g n)
    (hgn:(g:ℝ) ≤ alpha*(n:ℝ)) (X:G.Moduli g n (fun _=>0)) :
    (filledModifiedMeasure (sourceC Top A AC B W g n hs X) univ).toReal≤
      2*Real.pi*(2*alpha+1)*(n:ℝ)+(100*collarB^2)*
        shortInverseClassSum (sourceLift W g n hs X).group (source_actual_area_finite W hs X) collarDelta := by
  have hi:=original_source_short_nonnegative Top A AC B W g n hs X collarDelta
  have he:=modified_area_upper (sourceC Top A AC B W g n hs X)
  change filledModifiedMeasure (sourceC Top A AC B W g n hs X) univ≤
    OrbitSurface.area (sourceLift W g n hs X).group univ+ENNReal.ofReal
      ((100*collarB^2)*(∑c∈sourceShortClasses (sourceC Top A AC B W g n hs X),
        (Classes.length (sourceLift W g n hs X).group c)⁻¹)) at he
  rw [source_selected_inverse_eq Top A AC B W g n hs X] at he
  have hfin:OrbitSurface.area (sourceLift W g n hs X).group univ≠⊤:=source_actual_area_finite W hs X
  have hr:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) he
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,original_source_area Top A AC B W g n hs X] at hr
  have hp:0 ≤ 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)) := by
    have hh:(2:ℝ)<2*(g:ℝ)+(n:ℝ):=by exact_mod_cast hs
    exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith)
  rw [ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (mul_nonneg (by positivity) hi)] at hr
  have hbase:2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))≤2*Real.pi*(2*alpha+1)*(n:ℝ) := by
    have hpi:=Real.pi_pos
    nlinarith
  exact hr.trans (add_le_add hbase le_rfl)
end WP.V5.Spectral.ActualLowMean
