import Papers.WP.Proof.Local.OverlapSpatial.PositiveCompact
import Papers.WP.Proof.Local.JointTupleKernel.Bounds
import Papers.WP.Proof.Local.CarrierCountEnvelope.PositiveCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapNormalized
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.V5.Stage1.BoundedCarrierCount WP.Geometry.HyperbolicCusps WP.V5.Stage1.OverlapCover

open WP.V5.Stage1.OverlapSpatial
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
include T S0

/-- Homogeneous test constant: C is chosen BEFORE the bound Ctest and all
actual tests. Thus Ctest=norm(f)^2 gives the source O(g)norm(f)^2 with no
hidden test-size dependence in C. -/
theorem original_overlap_homogeneous_envelope_positive_compact
    (FH : FixedFrameHaarGeometry) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 1≤j)
    (ell U : ℝ) (hell : 0<ell) (hLU : ell≤U) :
    ∃(C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (hstable : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U → ∀Ctest : ℝ,0≤Ctest →
      ∃Z : G.Moduli g n (fun _=>0)→ℝ≥0∞,Measurable Z ∧
        (∀SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hcA g n X),
          ∀F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞,
          Measurable (Function.uncurry F) → (∀a b,F a b≤ENNReal.ofReal Ctest) →
          ∀X : G.Moduli g n (fun _=>0),
            sourceOverlapIntegral (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
              (SP X) R j F≤Z X) ∧
        (∫⁻X,Z X ∂wpProbability G g n)≤ENNReal.ofReal (C*(g : ℝ)*Ctest):=by
  have hW : 0≤overlapBudget R j:=by unfold overlapBudget; positivity
  have hrho : 0≤R/2:=by positivity
  obtain ⟨M,hM⟩:=JointTupleKernel.uniform_quotientJointTupleSum_bound R hR
  obtain ⟨Cc,N0,hCc,hN0,hCount⟩:=CountEnvelope.bounded_physical_carrier_measurable_envelope_positive_compact
    A T hcA W0 S0 (overlapBudget R j) (overlapBudget R j) ell U hW hell hLU
  let K : ℝ≥0∞:=(M : ℝ≥0∞)^(2*j)*
    (ENNReal.ofReal (overlapBudget R j)+ENNReal.ofReal
      (((WP.V5.Stage1.JointTopology.eulerCap (overlapBudget R j)+2 : ℕ) : ℝ)*
        overlapBudget R j*Real.sinh (R/2)))^2
  have hKt : K≠∞:=by dsimp only [K];finiteness
  have hKpos : 0<K.toReal+1:=by positivity
  have hK : K≤ENNReal.ofReal (K.toReal+1):=by
    calc
      K=ENNReal.ofReal K.toReal:=(ENNReal.ofReal_toReal hKt).symm
      _≤_:=ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(K.toReal+1)*Cc,N0,mul_pos hKpos hCc,hN0,?_⟩
  intro g n hstable hg hd Ctest hCtest
  obtain ⟨E,hE,hDom,hMean⟩:=hCount g n hstable hg hd
  let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hstable
  refine ⟨fun X=>(ENNReal.ofReal Ctest*K)*E X,hE.const_mul _,?_,?_⟩
  · intro SP F hF hBound X
    let B:=A.model g n X
    let hc:=hcA g n X
    let h:=SB.regularity g n hstable X
    let l:=chosenSourceLift B.surface
    have hEach : ∀(Y : PhysicalBoundedCarrier B hc (SP X) (overlapBudget R j) (overlapBudget R j))
        (x y : FrameBundle (starGroup B hc l (beta X) h (carrierRecord B hc l (beta X) (SP X) Y.val)).val),
        JointTupleKernel.quotientJointTupleSum
          (starGroup B hc l (beta X) h (carrierRecord B hc l (beta X) (SP X) Y.val)).val R j F (x,y)≤
            (M : ℝ≥0∞)^(2*j)*ENNReal.ofReal Ctest:=
      fun Y x y=>hM _ j F (ENNReal.ofReal Ctest) hBound (x,y)
    calc
      _≤CountedCollar.twoRootIntegralSum B hc l (beta X) h (SP X)
          (overlapBudget R j) (overlapBudget R j) (R/2)
          (fun Y=>JointTupleKernel.quotientJointTupleSum
            (starGroup B hc l (beta X) h (carrierRecord B hc l (beta X) (SP X) Y.val)).val R j F):=
        original_overlap_integral_le_record_collar_sum B hc h l (beta X) (SP X) FH R j hj F hF
      _≤(Nat.card (PhysicalBoundedCarrier B hc (SP X) (overlapBudget R j) (overlapBudget R j)) : ℝ≥0∞)*
          (((M : ℝ≥0∞)^(2*j)*ENNReal.ofReal Ctest)*
            (ENNReal.ofReal (overlapBudget R j)+ENNReal.ofReal
              (((WP.V5.Stage1.JointTopology.eulerCap (overlapBudget R j)+2 : ℕ) : ℝ)*
                overlapBudget R j*Real.sinh (R/2)))^2):=
        CountedCollar.sum_actual_record_two_root_integrals_le_count B hc l (beta X) h (SP X)
          (overlapBudget R j) (overlapBudget R j) hW (R/2) hrho _
          ((M : ℝ≥0∞)^(2*j)*ENNReal.ofReal Ctest) hEach
      _=(ENNReal.ofReal Ctest*K)*
          (Nat.card (PhysicalBoundedCarrier B hc (SP X) (overlapBudget R j) (overlapBudget R j)) : ℝ≥0∞):=by
        dsimp only [K];ac_rfl
      _≤(ENNReal.ofReal Ctest*K)*E X:=mul_le_mul' le_rfl (hDom X (SP X))
  · rw [lintegral_const_mul _ hE]
    calc
      _≤(ENNReal.ofReal Ctest*K)*ENNReal.ofReal (Cc*(g : ℝ)):=mul_le_mul' le_rfl hMean
      _≤(ENNReal.ofReal Ctest*ENNReal.ofReal (K.toReal+1))*ENNReal.ofReal (Cc*(g : ℝ)):=
        mul_le_mul' (mul_le_mul' le_rfl hK) le_rfl
      _=ENNReal.ofReal (((K.toReal+1)*Cc)*(g : ℝ)*Ctest):=by
        rw [←ENNReal.ofReal_mul hCtest,←ENNReal.ofReal_mul (mul_nonneg hCtest hKpos.le)]
        congr 1
        ring

end WP.V5.Stage1.OverlapNormalized
