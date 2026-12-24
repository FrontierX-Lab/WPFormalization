import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Parts
import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.WPFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.Stage1.PairTypedSigned
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.SignedRecords WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift WP.V5.RawFibre
open WP.V5.Local.TupleIntegral WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.PairTypedWP WP.V5.Stage1.PairSigned WP.Geometry.HyperbolicCusps
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}{g n:ℕ}
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
 (hs:WP.Stable g n)(k1 k2:ℕ)(tg ta:Fin 2→ℕ)

def originalTypedSignedPairSum (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ)(q:(Fin k→PSL2)→ℝ)(X:G.Moduli g n (fun _=>0)):ℝ:=
  physicalTypedSignedPairSum (A.model g n X) (hcA g n X) (SB.regularity g n hs X)
    (chosenSourceLift (A.model g n X).surface) (beta X)
    (FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface)) k1 k2 tg ta R S j k f q

theorem original_typed_NN_eq_mass (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)(X:G.Moduli g n (fun _=>0)):
    originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k f q X=
      physicalTypedNNPairMass (A.model g n X) (hcA g n X) (SB.regularity g n hs X)
        (chosenSourceLift (A.model g n X).surface) (beta X)
        (FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface)) k1 k2 tg ta R S j k f q:=by
  unfold originalTypedPairSum physicalTypedNNPairMass
  simp only [WP.V5.Stage1.PhysicalPairCut.physicalProduct]
  rw [ENNReal.tsum_prod']

theorem original_typed_NN_le_disjoint (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞)(X:G.Moduli g n (fun _=>0)):
    originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k f q X≤
      WP.V5.Stage1.GlobalPairWP.originalDisjointPairSum (SB:=SB) A hcA hs R S j k f q X:=by
  rw [original_typed_NN_eq_mass A hcA beta hs k1 k2 tg ta]
  exact (typed_mass_le_disjoint_mass _ _ _ _ _ _ k1 k2 tg ta R S j k f q).trans_eq
    (physical_pair_mass_eq_double _ _ _ _ R S j k f q)

theorem original_typed_signed_parts (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(X:G.Moduli g n (fun _=>0)):
    originalTypedSignedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
      (extendWindowTest f.val) (extendWindowTest q.val) X=
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X).toReal-
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a)) X).toReal-
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X).toReal+
      (originalTypedPairSum (SB:=SB) A hcA beta hs k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a)) X).toReal:=by
  simp_rw [original_typed_NN_eq_mass A hcA beta hs k1 k2 tg ta]
  exact (actual_typed_signed_pair_parts _ _ _ _ _ _ k1 k2 tg ta R S hR hS j k f q).2

end WP.V5.Stage1.PairTypedSigned
