import Papers.WP.Proof.Spectral.Funnel.UnframedPair.UnframedPairNormalization
import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent

/-! The same matrix pair determines the actual PSL group and hence its
actual critical exponent. No arbitrary exponent or model field is assigned. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UnframedPairProof
open WP.V5.Task2.CriticalMoving WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.ConjugateExponentProof
open WP.V5.Spectral.HeckePoincareProof
open scoped MatrixGroups UpperHalfPlane

lemma project_conjugated_subgroup (Delta : Subgroup SL(2,ℝ)) (C : SL(2,ℝ)) :
    (Delta.map (QuotientGroup.mk' (Subgroup.center SL(2,ℝ)))).map
      (MulAut.conj (QuotientGroup.mk C : PSL2)).toMonoidHom=
    (Delta.map (MulAut.conj C).toMonoidHom).map (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))) := by
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1

/-- The input fixes the literal entire actual group from its two cusp lifts.
Trace conditions are actual matrix equalities, not a hidden model isometry. -/
theorem actual_pair_psl_conjugacy (Gamma : SurfaceGroup) (X Y : SL(2,ℝ)) (w : ℝ) (hw : 2 < w)
    (hGamma : Gamma.val.group=(Subgroup.closure {X,Y}).map
      (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))))
    (hX : Matrix.trace X.val=2) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-w^2) :
    ∃ C : PSL2, Gamma.val.group.map (MulAut.conj C).toMonoidHom=(parabolicSurfaceGroup w hw).val.group := by
  obtain ⟨C,hC⟩:=unframed_pair_group_normalization X Y w (by linarith) hX hY hXY
  refine ⟨QuotientGroup.mk C,?_⟩
  rw [hGamma,project_conjugated_subgroup,hC]
  exact (sourcePSLHom_range w).symm

/-- Exact source-waist normalization inherits the actual exponent, with no
frame, no supplied convergence and no spectral beta assertion. -/
theorem actual_pair_waist_exponent (Gamma : SurfaceGroup) (X Y : SL(2,ℝ)) (s : ℝ) (hs : 0 < s)
    (hGamma : Gamma.val.group=(Subgroup.closure {X,Y}).map
      (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))))
    (hX : Matrix.trace X.val=2) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-(2*Real.cosh (s/4))^2) :
    surfaceCriticalExponent Gamma=heckeExponent (2*Real.cosh (s/4)) := by
  obtain ⟨C,hC⟩:=actual_pair_psl_conjugacy Gamma X Y _ (source_waist_parameter_gt_two s hs)
    hGamma hX hY hXY
  exact conjugate_waist_exponent Gamma C s hs hC

/-- The physical negative peripheral product trace is converted exactly to
its source-waist coordinate; no absolute-trace sign ambiguity is suppressed. -/
theorem physical_trace_pair_exponent (Gamma : SurfaceGroup) (X Y : SL(2,ℝ)) (s : ℝ) (hs : 0 < s)
    (hGamma : Gamma.val.group=(Subgroup.closure {X,Y}).map
      (QuotientGroup.mk' (Subgroup.center SL(2,ℝ))))
    (hX : Matrix.trace X.val=2) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=-(2*Real.cosh (s/2))) :
    surfaceCriticalExponent Gamma=heckeExponent (2*Real.cosh (s/4)) := by
  apply actual_pair_waist_exponent Gamma X Y s hs hGamma hX hY
  have hd:=Real.cosh_two_mul (s/4)
  have hi:=Real.cosh_sq_sub_sinh_sq (s/4)
  rw [show 2*(s/4)=s/2 by ring] at hd
  rw [hXY]
  nlinarith

end WP.V5.Spectral.UnframedPairProof
