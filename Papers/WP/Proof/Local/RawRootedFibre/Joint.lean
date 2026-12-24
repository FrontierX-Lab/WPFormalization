import Papers.WP.Proof.Local.RawRootedFibre.Producer
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! Joint Borel descent on the EXISTING actual total marking quotient.
The generic representative premise is discharged by the unique producer;
no new Borel source field, sigma algebra or measurable selector is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.RawFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.ActualSupportRegularity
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

include hF in
/-- ONE joint Borel function on the original total moduli quotient restricts
to every physical slice of the same actual family. The witness is produced
from the two actual NN functions, before all slice vectors and points. -/
theorem joint_source_fibre (g n:ℕ)(st:WP.Stable g n)(Z:Set (Fin n))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    ∃q:TotalModuli (W0.typeData g n st).referencePeripheral Z→ℝ,
      @Measurable (TotalModuli (W0.typeData g n st).referencePeripheral Z) ℝ
        (borel (TotalModuli (W0.typeData g n st).referencePeripheral Z)) inferInstance q ∧
      ∀(L:LengthFace n Z)(X:BorderedWP.Moduli (W0.typeData g n st).referencePeripheral L.val),
        F g n st L.val L.nonnegative R hR j hj f
          ((S.typeSource g n st).toOriginal L.val L.nonnegative X)=
          q (moduliSlice (W0.typeData g n st).referencePeripheral L X) := by
  let Ref:=(W0.typeData g n st).referencePeripheral
  let fp:=fun a=>ENNReal.ofReal (extendWindowTest f.val a)
  let fn:=fun a=>ENNReal.ofReal (-extendWindowTest f.val a)
  have hp:Measurable fp:=(measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hn:Measurable fn:=(measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal
  let q:TotalModuli Ref Z→ℝ:=fun t=>
    (totalActualFibre Ref R j fp hp Z t).toReal-(totalActualFibre Ref R j fn hn Z t).toReal
  refine ⟨q,?_,?_⟩
  · exact (measurable_totalActualFibre Ref R j fp hp Z).ennreal_toReal.sub
      (measurable_totalActualFibre Ref R j fn hn Z).ennreal_toReal
  · intro L X
    obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation Ref L.val,toModuli rho=X:=Quot.exists_rep X
    rw [←hrho,hF]
    dsimp only [q]
    rw [totalActualFibre_moduliSlice,totalActualFibre_moduliSlice,
      moduliScalar_toModuli,moduliScalar_toModuli]
    obtain ⟨C,hC,hfC⟩:=f.property.2
    exact (represented_window_signed_parts (W0.typeData g n st) R hR L.val rho j f.val
      f.property.1 C hC hfC).2.2.2.2

end WP.V5.RawFibre
