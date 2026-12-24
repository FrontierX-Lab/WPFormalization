import Papers.WP.Proof.Local.NonannularPairPartition.Budget
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! Genuine L2 membership of the original positive source statistic.
Only ordinary WP probability and the actual physical-area dictionary are
used; variance convergence is not a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.NonannularPairPartition
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation
open WP.V5.CutSupport WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CoherentLift WP.V5.RawFibre WP.V5.OuterSigned
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The SAME actual sourceSigned/physicalArea is square integrable.
The primitive cap and normal area denominator supply its bound internally. -/
theorem actual_nonnegative_nonannular_memLp_two
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
    (SB : SourceBundle A hc) (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hg : 3≤g) (hs : WP.Stable g n)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j)
    (hpos : ∀a,0≤f.val a) :
    MemLp (fun X : G.Moduli g n (fun _=>0)=>
      sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f.val)/
        (2*Real.pi*(2*(g : ℝ)-2+(n : ℝ)))) 2 (wpProbability G g n):=by
  obtain ⟨C,hC,hb⟩:=f.property.2
  obtain ⟨M,hM⟩:=actual_nonnegative_sourceSigned_uniform_bound.{u,w} R hR
  let beta:=sourceCuspEquiv W0 g n hs
  have hLabels : SourceLabelsAgree A hc beta W0 hs:=fun X i=>sourceCuspEquiv_labels W0 g n hs X i
  have h11 : (g,n)≠(1,1):=by intro he;have he':g=1:=congrArg Prod.fst he;omega
  have h20 : (g,n)≠(2,0):=by intro he;have he':g=2:=congrArg Prod.fst he;omega
  have hmeas:=(measurable_sourceSigned (SB:=SB) A hc hs T W0 S0 beta hLabels h11 h20
    R hR j hj f.val f.property.1 C hC hb).div_const ((2*Real.pi*(2*(g : ℝ)-2+(n : ℝ))))
  have hProb : wpProbability G g n univ≤1:=by
    rw [wpProbability,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  let _ : IsFiniteMeasure (wpProbability G g n):=⟨lt_of_le_of_lt hProb ENNReal.one_lt_top⟩
  have hArea : 0<(2*Real.pi*(2*(g : ℝ)-2+(n : ℝ))):=by
    have he : (2 : ℝ)<2*(g : ℝ)+(n : ℝ):=by exact_mod_cast hs
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  apply MemLp.of_bound hmeas.aestronglyMeasurable ((M : ℝ)^j*C)
  apply Filter.Eventually.of_forall
  intro X
  let B:=A.model g n X
  let SP:=FinitePrimitive.originalSupportingPieces B (hc g n X) (chosenSourceLift B.surface)
  have hp (a) : 0≤extendWindowTest f.val a:=by
    unfold extendWindowTest
    split_ifs with ha
    · exact hpos ⟨a,ha⟩
    · rfl
  have hbExt (a) : |extendWindowTest f.val a|≤C:=by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hb t) a
  have hA : (B.surface.area univ).toReal=(2*Real.pi*(2*(g : ℝ)-2+(n : ℝ))):=by
    change ((A.model g n X).surface.area univ).toReal=(2*Real.pi*(2*(g : ℝ)-2+(n : ℝ)))
    rw [←SB.area_eq_source g n hs X,SB.actualArea g n hs X]
    exact ENNReal.toReal_ofReal hArea.le
  have hbound:=hM B (hc g n X) (SB.regularity g n hs X) (chosenSourceLift B.surface)
    SP j hj (extendWindowTest f.val) (measurable_extendWindowTest f.val f.property.1) hp C hC hbExt
  rw [hA] at hbound
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hArea]
  exact (div_le_iff₀ hArea).mpr hbound

end WP.V5.Stage1.NonannularPairPartition
