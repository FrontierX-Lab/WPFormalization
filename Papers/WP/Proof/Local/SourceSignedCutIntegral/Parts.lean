import Papers.WP.Proof.Local.RawRootedFibre.SignedCut
import Papers.WP.Proof.Local.RawRootedWPChild.Product

/-! Actual signed calculus for the already produced raw family. Generic
representative identities below are supplied internally by its producer;
no bound, integrability or desired W.7 law is a new source premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedCutIntegral
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.RawFibre WP.V5.RawChildProduct
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))
include hF

theorem represented_positive_value (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L) :
    F g n st L hL R hR j hj (positiveTest f)
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      (actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)).toReal := by
  obtain ⟨C,hC,hbound⟩:=(positiveTest f).property.2
  have hp:=represented_window_signed_parts (W0.typeData g n st) R hR L rho j
    (positiveTest f).val (positiveTest f).property.1 C hC hbound
  have hplus:(fun a=>ENNReal.ofReal (extendWindowTest (positiveTest f).val a))=
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a)):=by
    funext a
    rw [extend_positiveTest]
    by_cases h:0≤extendWindowTest f.val a
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
  have hminus:(fun a=>ENNReal.ofReal (-extendWindowTest (positiveTest f).val a))=(fun _=>0):=by
    funext a
    rw [extend_positiveTest]
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_max_right _ _))
  rw [hF,hp.2.2.2.2,hplus,hminus,actualFibre_zero,ENNReal.toReal_zero,sub_zero]

theorem represented_actual_parts (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L) :
    F g n st L hL R hR j hj f ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      F g n st L hL R hR j hj (positiveTest f) ((S.typeSource g n st).toOriginal L hL (toModuli rho))-
      F g n st L hL R hR j hj (negativeTest f) ((S.typeSource g n st).toOriginal L hL (toModuli rho)) := by
  have hp:=represented_positive_value W0 S F hF g n st L hL R hR j hj f rho
  have hn:=represented_positive_value W0 S F hF g n st L hL R hR j hj (negateTest f) rho
  simp only [extend_negateTest] at hn
  change F g n st L hL R hR j hj (negativeTest f) _=_ at hn
  rw [hF,hp,hn]
  obtain ⟨C,hC,hbound⟩:=f.property.2
  exact (represented_window_signed_parts (W0.typeData g n st) R hR L rho j f.val f.property.1 C hC hbound).2.2.2.2

theorem actual_family_parts (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(Y:G.Moduli g n L) :
    F g n st L hL R hR j hj f Y=
      F g n st L hL R hR j hj (positiveTest f) Y-F g n st L hL R hR j hj (negativeTest f) Y := by
  let q:=((S.typeSource g n st).toOriginal L hL).symm Y
  obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L,
      toModuli rho=q:=Quot.exists_rep q
  have hy:((S.typeSource g n st).toOriginal L hL) (toModuli rho)=Y:=by
    rw [hrho]
    exact ((S.typeSource g n st).toOriginal L hL).apply_symm_apply Y
  rw [←hy]
  exact represented_actual_parts W0 S F hF g n st L hL R hR j hj f rho

theorem integrable_actual_family (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    Integrable (F g n st L hL R hR j hj f) (G.wpMeasure g n L) := by
  have he:=funext (family_value W0 S F hF g n st L hL R hR j hj f)
  rw [he]
  obtain ⟨C,hC,hbound⟩:=f.property.2
  exact integrable_sameGSignedFibre (W0.typeData g n st) (S.typeSource g n st)
    L hL R hR j f.val f.property.1 C hC hbound

theorem actual_WP_integral_parts (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (∫Y,F g n st L hL R hR j hj f Y ∂G.wpMeasure g n L)=
      (∫Y,F g n st L hL R hR j hj (positiveTest f) Y ∂G.wpMeasure g n L)-
      (∫Y,F g n st L hL R hR j hj (negativeTest f) Y ∂G.wpMeasure g n L) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (actual_family_parts W0 S F hF g n st L hL R hR j hj f)),
    integral_sub (integrable_actual_family W0 S F hF g n st L hL R hR j hj (positiveTest f))
      (integrable_actual_family W0 S F hF g n st L hL R hR j hj (negativeTest f))]


theorem actual_family_positive_nonneg (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(Y:G.Moduli g n L) :
    0≤F g n st L hL R hR j hj (positiveTest f) Y := by
  let q:=((S.typeSource g n st).toOriginal L hL).symm Y
  obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L,
      toModuli rho=q:=Quot.exists_rep q
  have hy:((S.typeSource g n st).toOriginal L hL) (toModuli rho)=Y:=by
    rw [hrho]
    exact ((S.typeSource g n st).toOriginal L hL).apply_symm_apply Y
  rw [←hy,represented_positive_value W0 S F hF]
  exact ENNReal.toReal_nonneg

theorem measurable_actual_family (g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    Measurable (F g n st L hL R hR j hj f) := by
  have he:=funext (family_value W0 S F hF g n st L hL R hR j hj f)
  rw [he]
  obtain ⟨C,hC,hbound⟩:=f.property.2
  exact measurable_sameGSignedFibre (W0.typeData g n st) (S.typeSource g n st)
    L hL R hR j f.val f.property.1 C hC hbound

end WP.V5.SignedCutIntegral
