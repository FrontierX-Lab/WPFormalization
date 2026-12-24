import Papers.WP.Proof.Local.OverlapSpatial.Unfold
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
namespace WP.V5.Stage1.OverlapSpatial
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.V5.Stage1.BoundedCarrierCount WP.Geometry.HyperbolicCusps WP.V5.Stage1.OverlapCover

/-- Literal ORIGINAL two-root physical-overlap integral before surface-area
normalization. The actual support event and both actual primitive windows
are unchanged; no code/carrier choice is part of the observable. -/
def sourceOverlapIntegral (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (j : ℕ) (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) : ℝ≥0∞:=
  ∫⁻x in frameFundamentalSet (sourceGroup B.surface h),
    ∫⁻y in frameFundamentalSet (sourceGroup B.surface h),
      ∑'p : SourcePair B hc h SP R j x y,
        F (readTuple (sourceGroup B.surface h) j x p.val.1)
          (readTuple (sourceGroup B.surface h) j y p.val.2)
        ∂modelFrameHaar ∂modelFrameHaar

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
include T S0

/-- A TRUE measurable WP O(g) envelope for the ORIGINAL overlap integral,
with one envelope before ALL support creators and ALL bounded joint tests.
The actual enclosing carrier, cosets, spatial unfolding and WP count are
supplied by their own producers. This is positive compact n/g and large g,
not the lambda=0/infinity or bounded-genus regimes. -/
theorem original_overlap_integral_measurable_envelope_positive_compact
    (FH : FixedFrameHaarGeometry) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 1≤j)
    (Ctest ell U : ℝ) (hell : 0<ell) (hLU : ell≤U) :
    ∃(C : ℝ) (N0 : ℕ),0<C ∧ 3≤N0 ∧ ∀(g n : ℕ) (hstable : WP.Stable g n),
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      ∃Z : G.Moduli g n (fun _=>0)→ℝ≥0∞,Measurable Z ∧
        (∀SP : ∀X : G.Moduli g n (fun _=>0),SupportingPieceClassics (A.model g n X) (hcA g n X),
          ∀F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞,
          Measurable (Function.uncurry F) → (∀a b,F a b≤ENNReal.ofReal Ctest) →
          ∀X : G.Moduli g n (fun _=>0),
            sourceOverlapIntegral (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
              (SP X) R j F≤Z X) ∧
        (∫⁻X,Z X ∂wpProbability G g n)≤ENNReal.ofReal (C*(g : ℝ)):=by
  have hW : 0≤overlapBudget R j:=by unfold overlapBudget; positivity
  have hrho : 0≤R/2:=by positivity
  obtain ⟨M,hM⟩:=JointTupleKernel.uniform_quotientJointTupleSum_bound R hR
  obtain ⟨Cc,N0,hCc,hN0,hCount⟩:=CountEnvelope.bounded_physical_carrier_measurable_envelope_positive_compact
    A T hcA W0 S0 (overlapBudget R j) (overlapBudget R j) ell U hW hell hLU
  let K : ℝ≥0∞:=((M : ℝ≥0∞)^(2*j)*ENNReal.ofReal Ctest)*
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
  intro g n hstable hg hd
  obtain ⟨E,hE,hDom,hMean⟩:=hCount g n hstable hg hd
  let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hstable
  refine ⟨fun X=>K*E X,hE.const_mul K,?_,?_⟩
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
      _≤(Nat.card (PhysicalBoundedCarrier B hc (SP X) (overlapBudget R j) (overlapBudget R j)) : ℝ≥0∞)*K:=
        CountedCollar.sum_actual_record_two_root_integrals_le_count B hc l (beta X) h (SP X)
          (overlapBudget R j) (overlapBudget R j) hW (R/2) hrho _
          ((M : ℝ≥0∞)^(2*j)*ENNReal.ofReal Ctest) hEach
      _≤K*E X:=by rw [mul_comm];exact mul_le_mul' le_rfl (hDom X (SP X))
  · rw [lintegral_const_mul _ hE]
    calc
      _≤K*ENNReal.ofReal (Cc*(g : ℝ)):=mul_le_mul' le_rfl hMean
      _≤ENNReal.ofReal (K.toReal+1)*ENNReal.ofReal (Cc*(g : ℝ)):=mul_le_mul' hK le_rfl
      _=ENNReal.ofReal (((K.toReal+1)*Cc)*(g : ℝ)):=by
        rw [←ENNReal.ofReal_mul hKpos.le,mul_assoc]

end WP.V5.Stage1.OverlapSpatial
