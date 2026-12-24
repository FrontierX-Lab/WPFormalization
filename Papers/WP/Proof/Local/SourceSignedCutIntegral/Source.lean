import Papers.WP.Proof.Local.SourceSignedCutIntegral.Sum

/-! Actual signed full-child WP source formula. The finite cutoff and all
absolute-integrability obligations come from the proved original source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedCutIntegral
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SignedWP
open WP.V5.RawFibre WP.V5.RawChildProduct WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSlots
open WP.V5.NativeRootBudget WP.V5.Stage1.TrueCutRecording WP.V5.CutRootWP
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
  (F:FibreFamily G)(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
  (hLarge:rootCap R j+2<g)

abbrev CutCase := Σr:Fin (rootCap R j+3),T.Orbit g n r.val

def caseMeasure (q:CutCase T g n R j) : Measure (PositiveLengths q.1.val) :=
  positiveLengthMeasure.restrict {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)}

def caseCoefficient (q:CutCase T g n R j) : ℝ≥0∞ :=
  (q.1.val.factorial:ℝ≥0∞)⁻¹*((T.cut q.2).orientationStabilizerIndex:ℝ≥0∞)⁻¹

def caseNN (f:BorelWindowTest R j)(q:CutCase T g n R j)(x:PositiveLengths q.1.val) : ℝ≥0∞ :=
  caseCoefficient T g n R j q*
    ((∫⁻Y:PieceTuple (G:=G) (T.cut q.2) x.val,
      rawSlotValue F (T.cut q.2) (T.cut_stable q.2) (rootCap R j) g
        (T.cut_connected q.2) (T.cut_euler q.2) hLarge R hR j hj f x Y
          ∂pieceWP (G:=G) (T.cut q.2) x.val)*∏e,ENNReal.ofReal (x.val e))

def caseSigned (f:BorelWindowTest R j)(q:CutCase T g n R j)(x:PositiveLengths q.1.val) : ℝ :=
  (caseCoefficient T g n R j q).toReal*
    signedRootWPValue F (T.cut q.2) (T.cut_stable q.2) (rootCap R j) R hR j hj f x*
      ∏e,x.val e

theorem caseCoefficient_ne_top (q:CutCase T g n R j) : caseCoefficient T g n R j q≠⊤ := by
  have hf:(q.1.val.factorial:ℝ≥0∞)≠0:=by exact_mod_cast Nat.factorial_ne_zero q.1.val
  have hi:((T.cut q.2).orientationStabilizerIndex:ℝ≥0∞)≠0:=by
    exact_mod_cast (T.cut q.2).orientationStabilizerIndex_pos.ne'
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hf) (ENNReal.inv_ne_top.mpr hi)

theorem case_sum_eq_rawSlotIntegral (f:BorelWindowTest R j) :
    (∑q:CutCase T g n R j,∫⁻x,caseNN F T g n R hR j hj hLarge f q x
      ∂caseMeasure T g n R j q)=rawSlotIntegral F T g n R hR j hj hLarge f := by
  rw [Fintype.sum_sigma]
  calc
    _=∑r:Fin (rootCap R j+3),(r.val.factorial:ℝ≥0∞)⁻¹*
        ∑o:T.Orbit g n r.val,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
          ∫⁻x:PositiveLengths r.val in {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)},
            (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
              rawSlotValue F (T.cut o) (T.cut_stable o) (rootCap R j) g
                (T.cut_connected o) (T.cut_euler o) hLarge R hR j hj f x Y
                  ∂pieceWP (G:=G) (T.cut o) x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
      apply Finset.sum_congr rfl
      intro r _hr
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _ho
      unfold caseNN
      rw [lintegral_const_mul' _ _ (caseCoefficient_ne_top T g n R j ⟨r,o⟩)]
      dsimp only [caseCoefficient,caseMeasure]
      exact mul_assoc _ _ _
    _=_:=by
      unfold rawSlotIntegral
      exact Fin.sum_univ_eq_sum_range (fun r:ℕ=>
        (r.factorial:ℝ≥0∞)⁻¹*∑o:T.Orbit g n r,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
          ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)},
            (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
              rawSlotValue F (T.cut o) (T.cut_stable o) (rootCap R j) g
                (T.cut_connected o) (T.cut_euler o) hLarge R hR j hj f x Y
                  ∂pieceWP (G:=G) (T.cut o) x.val)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)
        (rootCap R j+3)

variable {A:AmbientRealization H}{hc:CompleteAmbient A}{SB:SourceBundle A hc}
  (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
    (R0:ℝ)(hR0:0≤R0)(j0:ℕ)(hj0:0<j0)(f:BorelWindowTest R0 j0)
    (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R0 hR0 j0 hj0 f
      ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R0 j0 (extendWindowTest f.val))

include hF in
theorem caseSigned_eq_NN_parts (f:BorelWindowTest R j)(q:CutCase T g n R j)(x:PositiveLengths q.1.val) :
    caseSigned F T g n R hR j hj f q x=
      (caseNN F T g n R hR j hj hLarge (positiveTest f) q x).toReal-
      (caseNN F T g n R hR j hj hLarge (negativeTest f) q x).toReal := by
  have hJ:(∏e,ENNReal.ofReal (x.val e)).toReal=∏e,x.val e:=by
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro e _he
    exact ENNReal.toReal_ofReal (x.property e).le
  unfold caseSigned caseNN
  rw [signed_child_product_NN_parts W0 S F hF (T.cut q.2) (T.cut_stable q.2)
    (rootCap R j) g (T.cut_connected q.2) (T.cut_euler q.2) hLarge R hR j hj f x]
  simp only [ENNReal.toReal_mul,hJ]
  ring

end WP.V5.SignedCutIntegral
