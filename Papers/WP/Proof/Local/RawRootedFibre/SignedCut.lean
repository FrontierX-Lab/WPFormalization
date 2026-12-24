import Papers.WP.Proof.Local.RawRootedFibre.Integrals
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels
import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Integration

/-! The actual original signed expectation in terms of ONE raw represented
fibre family. Chosen cusp/Fricke witnesses are internal to the proof.
Compatible physical slot fibres remain: this is not the nominal W.7 regroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RawFibre
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.NativeRootBudget WP.V5.ActualSlots
open WP.V5.SlotQuotient WP.V5.OuterSigned WP.V5.Stage1.TrueCutRecording
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}

/-- The SAME full child WP point, with all original cusp slots and both
physical loop germs, evaluated by the raw actual function family. -/
def rawSlotValue (F:FibreFamily G){n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M g:ℕ)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(Y:PieceTuple (G:=G) D x.val) : ℝ≥0∞ :=
  ∑c:Fin D.components,if hroot:legitimateRoot D M c then
    (((slotCount D c).factorial:ℝ≥0∞)⁻¹)*
      ∑p:SlotPattern (slotCount D c),
        ∑_lab:PatternFibre D c (legitimateExterior D M g hConnected hEuler hLarge c hroot) p,
          ENNReal.ofReal (F (D.genus c) (D.boundaryCount c) (st c)
            (D.boundaryLengths x.val c) (cutLengthFace D x c).nonnegative
            R hR j hj f (Y c))
  else 0

/-- Literal physical lengths, full product of child WP measures, one
Jacobian and the corrected full-orbifold coefficient. No second volume
product or integral-valued result field is present. -/
def rawSlotIntegral (F:FibreFamily G)(T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
    (f:BorelWindowTest R j) : ℝ≥0∞ :=
  ∑r∈Finset.range (rootCap R j+3),(r.factorial:ℝ≥0∞)⁻¹*
    ∑o:T.Orbit g n r,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
      ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)},
        (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
          rawSlotValue F (T.cut o) (T.cut_stable o) (rootCap R j) g
            (T.cut_connected o) (T.cut_euler o) hLarge R hR j hj f x Y
              ∂pieceWP (G:=G) (T.cut o) x.val)*
          ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure

variable {A:AmbientRealization H}{hc:CompleteAmbient A}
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
theorem positive_component_eq {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (c:Fin D.components)(t:CutModuli (W0:=W0) (D:=D) S st) :
    ENNReal.ofReal (F (D.genus c) (D.boundaryCount c) (st c)
      (D.boundaryLengths t.1.val c) (cutLengthFace D t.1 c).nonnegative
      R hR j hj (positiveTest f) (t.2 c))=
      componentFibre W0 S D st R j
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal c t := by
  let X:=((S.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D t.1 c).nonnegative).symm (t.2 c)
  obtain ⟨rho,hrho⟩:∃rho:PieceRepresentation W0 D st t.1.val c,toModuli rho=X:=
    Quot.exists_rep X
  have hRep:representedBy W0 S D st t c rho:=by
    change (S.typeSource _ _ (st c)).toOriginal _
      (cutLengthFace D t.1 c).nonnegative (toModuli rho)=t.2 c
    exact (congrArg ((S.typeSource _ _ (st c)).toOriginal _
      (cutLengthFace D t.1 c).nonnegative) hrho).trans
      (((S.typeSource _ _ (st c)).toOriginal _ _).apply_symm_apply (t.2 c))
  rw [componentFibre_of_representedBy W0 S D st _ _ _ _ c t rho hRep]
  change (S.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D t.1 c).nonnegative (toModuli rho)=t.2 c at hRep
  rw [←hRep]
  exact family_positive_represented W0 S F hF _ _ (st c) _ _ R hR j hj f rho

include hF in
theorem rawSlotValue_positive_eq {n r:ℕ}(D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))(M g:ℕ)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (x:PositiveLengths r)(Y:PieceTuple (G:=G) D x.val) :
    rawSlotValue F D st M g hConnected hEuler hLarge R hR j hj (positiveTest f) x Y=
      patternCarrierObservable W0 S D st M g hConnected hEuler hLarge R j
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal ⟨x,Y⟩ := by
  unfold rawSlotValue patternCarrierObservable
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simp only [dite_eq_left hroot]
    congr 1
    apply Finset.sum_congr rfl
    intro p _hp
    apply Finset.sum_congr rfl
    intro lab _hlab
    exact positive_component_eq W0 S F hF D st R hR j hj f c ⟨x,Y⟩
  · simp only [dite_eq_right hroot]

include hF in
theorem rawSlotIntegral_positive_eq (T:MulticurveTopology.{u,v,w,z} G H)
    (g n:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)
    (f:BorelWindowTest R j) :
    rawSlotIntegral F T g n R hR j hj hLarge (positiveTest f)=
      patternCutIntegral (SB:=SB) (g:=g) (n:=n) A hc T W0 S R j hLarge
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal := by
  simp only [rawSlotIntegral,patternCutIntegral,patternCutRootIntegral,
    rawSlotValue_positive_eq W0 S F hF]

/-- ONE actual source family is PRODUCED. Every original cusp label and
Fricke representative is internal to the proof. Both full NN integrals
are finite before subtraction; no default Bochner value establishes this.
The remaining nominal-pattern/genus/cusp regrouping is not asserted. -/
theorem exists_actual_signed_wp_slot_formula :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n),
        (g,n)≠(1,1)→(g,n)≠(2,0)→
        ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
        rawSlotIntegral F T g n R hR j hj hLarge (positiveTest f)≠⊤ ∧
        rawSlotIntegral F T g n R hR j hj hLarge (negativeTest f)≠⊤ ∧
        (∫X,sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hg X)
          R j (extendWindowTest f.val) ∂G.wpMeasure g n (fun _=>0))=
          (rawSlotIntegral F T g n R hR j hj hLarge (positiveTest f)).toReal-
          (rawSlotIntegral F T g n R hR j hj hLarge (negativeTest f)).toReal := by
  obtain ⟨F,hF,_hUnique⟩:=exists_unique_actual_fibre_family W0 S
  have hRep:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
          R j (extendWindowTest f.val):=fun g n st L hL R hR j hj f rho=>
    (hF.1 g n st L hL R hR j hj f rho).2.2
  refine ⟨F,hRep,?_⟩
  intro T g n hg h11 h20 R hR j hj hLarge f
  let beta:=sourceCuspEquiv W0 g n hg
  have hLabels:SourceLabelsAgree A hc beta W0 hg:=fun X i=>sourceCuspEquiv_labels W0 g n hg X i
  obtain ⟨C,hC,hfC⟩:=f.property.2
  have hLaw:=original_signed_wp_all_physical_slot_patterns (SB:=SB) A hc hg T W0 S
    beta hLabels h11 h20 R hR j hj hLarge f.val f.property.1 C hC hfC
  have hp:=rawSlotIntegral_positive_eq W0 S F hRep T g n R hR j hj hLarge f
  have hn:=rawSlotIntegral_positive_eq W0 S F hRep T g n R hR j hj hLarge (negateTest f)
  simp only [extend_negateTest] at hn
  change rawSlotIntegral F T g n R hR j hj hLarge (negativeTest f)=_ at hn
  rw [hp,hn]
  exact hLaw

end WP.V5.RawFibre
