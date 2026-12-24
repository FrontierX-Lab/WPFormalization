import Papers.WP.Proof.Local.TwoRootFunctionalBounds.Uniform
import Papers.WP.Proof.Local.RawRootedFibre.Integrals

/-! The literal actual NN positive test-part is the ofReal of the proved
actual signed positive-part coordinate. No normalization/result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairPositive
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.ActualSignedFibre WP.V5.SignedWP WP.V5.RawFibre WP.V5.ActualCutFibres WP.V5.ActualSupportFunctor
open WP.V5.Stage1.PairSigned WP.V5.Stage1.PairWPProduct WP.V5.CutSupport WP.V5.GenuineChildCut
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- Identity on the actual SAME-G moduli point, with its existing original
quotient slice and actual represented group. Positive order is explicit. -/
theorem actual_component_positive_eq_signed {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (c : Fin D.components)
    (x : PositiveLengths r) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j)
    (Y : G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) :
    componentSliceFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal x c Y=
      ENNReal.ofReal (signedCoordinate W0 S0 D st R j (positiveTest f).val x c Y):=by
  obtain ⟨F,hActual,_hUnique⟩:=exists_unique_actual_fibre_family W0 S0
  have hF:=fun g n st L hL R hR j hj f rho=>(hActual.1 g n st L hL R hR j hj f rho).2.2
  let ref:=(W0.typeData _ _ (st c)).referencePeripheral
  let q:=((S0.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y
  obtain ⟨rho,hrho⟩:∃rho : MarkedRepresentation ref (D.boundaryLengths x.val c),toModuli rho=q:=
    Quot.exists_rep q
  have hY : (S0.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative
      (toModuli rho)=Y:=by
    rw [hrho]
    exact ((S0.typeSource _ _ (st c)).toOriginal _ _).apply_symm_apply Y
  have hp:=family_positive_represented W0 S0 F hF _ _ (st c) _ (cutLengthFace D x c).nonnegative
    R hR j hj f rho
  rw [family_value W0 S0 F hF] at hp
  rw [hY] at hp
  have he : componentSliceFibre W0 S0 D st R j
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal x c Y=
      actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (representedCoreGroup ref (D.boundaryLengths x.val c) rho):=by
    unfold componentSliceFibre
    rw [totalActualFibre_moduliSlice]
    change moduliScalar ref _ _ _ q=_
    rw [←hrho,moduliScalar_toModuli]
    rfl
  exact he.trans hp.symm

/-- The positive-part test retains the SAME supplied sup bound. -/
theorem positiveTest_bound {R : ℝ} {j : ℕ} (f : BorelWindowTest R j) (K : ℝ)
    (hK : 0≤K) (hfK : ∀a,|f.val a|≤K) : ∀a,|(positiveTest f).val a|≤K:=by
  intro a
  change |max (f.val a) 0|≤K
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hfK a)) hK

end WP.V5.Stage1.PairPositive
