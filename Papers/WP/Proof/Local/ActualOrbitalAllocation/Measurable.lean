import Papers.WP.Proof.Local.ActualOrbitalExpanded.Measurable
import Papers.WP.Proof.Local.ActualOrbitalBoundedClass.NN

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalAllocation
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalTypeBudget WP.V5.RootType WP.V5.Stage1.AnchoredMI
open WP.V5.OrbitalExpanded WP.V5.OrbitalBoundedClass
/-- The actual FULL finite source type expansion is Borel in physical
lengths. The finite matching universes are constant in x; no selector or
measurability hypothesis is added to the normal source. -/
theorem measurable_expanded_weight
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (g:ℕ)(hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (q:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    Measurable (fun x:PositiveLengths r=>rootTypeExpandedValue D g hEuler st q
      (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T)):=by
  have hw(c:Fin D.components):Measurable (fun x:PositiveLengths r=>
      D.volumeProduct G x.val*rootAverage M D st c x f T):=
    measurable_root_weight W0 Slices M N D st c f T B hf
  unfold rootTypeExpandedValue patternRootValue
  dsimp only
  apply Finset.measurable_sum
  intro k _hk
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro h _hh
  apply Finset.measurable_sum
  intro a _ha
  apply Finset.measurable_sum
  intro c _hc
  by_cases hp:D.genus c=h.val ∧cuspCount D c=a.val ∧2*h.val+a.val+k.val≤q+2
  · simp only [ite_eq_left hp]
    apply Finset.measurable_sum
    intro p _hp
    apply Finset.measurable_sum
    intro _A _hA
    exact hw c
  · simp only [ite_eq_right hp]
    exact measurable_const

/-- The actual NN cut integrand has the SAME one-factor-per-physical-edge
Jacobian, and is measurable for the finite integral interchange. -/
theorem measurable_expanded_integrand
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (g:ℕ)(hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (q:ℕ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    Measurable (fun x:PositiveLengths r=>
      ENNReal.ofReal (rootTypeExpandedValue D g hEuler st q
        (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T))*
          ∏e,ENNReal.ofReal (x.val e)):=by
  exact (measurable_expanded_weight W0 Slices M N D st g hEuler q f T B hf).ennreal_ofReal.mul (Finset.measurable_prod _
    (fun e _=>((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal))

end WP.V5.OrbitalAllocation
