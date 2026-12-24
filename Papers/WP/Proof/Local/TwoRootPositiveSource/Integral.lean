import Papers.WP.Proof.Local.TwoRootPositiveSource.Nonnegative

/-! Exact NN actual child WP integral to its literal source I_f, retaining
the original cusp-first slot order and the same actual family identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PositivePairSource
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.PairPositive WP.V5.Stage1.PairSigned WP.V5.Stage1.PairWPProduct
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The actual source positive-part integral is nonnegative before ANY
genus/cusp/length allocation is chosen. This is a pointwise-family proof. -/
theorem actual_sourceWPIntegral_positive_nonneg (h a k : ℕ) (st : WP.Stable h (a+k))
    (x : Fin k→ℝ) (hx : ∀i,0<x i) (R : ℝ) (hR : 0≤R)
    (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    0 ≤ sourceWPIntegral F h a k st x hx R hR j hj (positiveTest f):=by
  unfold sourceWPIntegral
  apply integral_nonneg
  intro Y
  rw [family_value W0 S0 F hF]
  unfold sameGSignedFibre
  apply actual_signedModuliFibre_nonneg
  intro t
  rw [extend_positiveTest]
  exact le_max_right _ _

include hF in
/-- The actual NN child measure integral equals the positive real source
integral. Positivity and integrability are proved on the same WP slice. -/
theorem actual_positive_component_source_integral {n r k : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c : Fin D.components)
    (lab : Fin k≃CarrierSide D c) (x : PositiveLengths r)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) (f : BorelWindowTest R j) :
    componentWPIntegral W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal x c=
      ENNReal.ofReal (sourceWPIntegral F (D.genus c) (cuspCount D c) k
        (stable_cusp_first D c lab (st c))
        (fun i=>x.val (edgeOf D c lab i)) (fun i=>x.property (edgeOf D c lab i))
        R hR j hj (positiveTest f)):=by
  unfold componentWPIntegral
  simp_rw [actual_component_positive_eq_signed W0 S0 D st c x R hR j hj f]
  rw [←ofReal_integral_eq_lintegral_ofReal
    (integrable_signedCoordinate W0 S0 D st R hR j (positiveTest f) x c)
    (Filter.Eventually.of_forall (actual_signedCoordinate_positive_nonneg W0 S0 D st c x R j f))]
  congr 1
  exact actual_signedRootIntegral_eq_source W0 S0 F hF D st c lab x R hR j hj (positiveTest f)

end WP.V5.Stage1.PositivePairSource
