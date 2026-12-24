import Papers.WP.Proof.Local.PhysicalCarrierPairs.Weighted

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.PhysicalPairs
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (P Q : SupportingPieceClassics B hc)

/-- Exact ordered TWO-carrier reindexing using ONLY the original two active
one-root equivalences. Independent arities/windows/tests and an arbitrary
physical-image interaction are retained; no second carrier/record type or
moduli-measurable selector is introduced. -/
theorem ordered_physical_carrier_pair_sum_eq_record_pair_sum
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (g : (Fin k→PSL2)→ℝ≥0∞) (hg : Measurable g)
    (K : Set B.surface.Point→Set B.surface.Point→ℝ≥0∞) :
    (∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      K Y.val Z.val*physicalCarrierFibre B hc h P R j f Y*physicalCarrierFibre B hc h Q S k g Z)=
    ∑'q : StarRecord B hc l beta,∑'r : StarRecord B hc l beta,
      K (codeImage B hc l (starRawCode B hc l beta q))
        (codeImage B hc l (starRawCode B hc l beta r))*
          starFibre B hc l beta h R j f q*starFibre B hc l beta h S k g r:=by
  calc
    _=∑'Y : CarrierImage B hc P,
        (∑'Z : CarrierImage B hc Q,K Y.val Z.val*physicalCarrierFibre B hc h Q S k g Z)*
          physicalCarrierFibre B hc h P R j f Y:=by
      apply tsum_congr
      intro Y
      calc
        _=∑'Z : CarrierImage B hc Q,
          (K Y.val Z.val*physicalCarrierFibre B hc h Q S k g Z)*physicalCarrierFibre B hc h P R j f Y:=by
            apply tsum_congr
            intro Z
            ac_rfl
        _=_:=ENNReal.tsum_mul_right
    _=∑'q : StarRecord B hc l beta,
        (∑'Z : CarrierImage B hc Q,
          K (codeImage B hc l (starRawCode B hc l beta q)) Z.val*physicalCarrierFibre B hc h Q S k g Z)*
            starFibre B hc l beta h R j f q:=
      weighted_physical_carrier_sum_eq_star_records B hc h l beta P R hR j f hf
        (fun U=>∑'Z : CarrierImage B hc Q,K U Z.val*physicalCarrierFibre B hc h Q S k g Z)
    _=_:=by
      apply tsum_congr
      intro q
      rw [weighted_physical_carrier_sum_eq_star_records B hc h l beta Q S hS k g hg
        (K (codeImage B hc l (starRawCode B hc l beta q)))]
      rw [←ENNReal.tsum_mul_right]
      apply tsum_congr
      intro r
      ac_rfl

/-- Literal disjoint-interior pair sum. Coincident nonempty carriers are
not silently included; shared boundary seams are not removed. The record
side uses the exact SAME physical open images and no abstract orbit tag. -/
theorem disjoint_physical_pair_sum_eq_record_pair_sum
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (g : (Fin k→PSL2)→ℝ≥0∞) (hg : Measurable g) :
    (∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      (if Disjoint Y.val Z.val then 1 else 0)*
        physicalCarrierFibre B hc h P R j f Y*physicalCarrierFibre B hc h Q S k g Z)=
    ∑'q : StarRecord B hc l beta,∑'r : StarRecord B hc l beta,
      (if Disjoint (codeImage B hc l (starRawCode B hc l beta q))
        (codeImage B hc l (starRawCode B hc l beta r)) then 1 else 0)*
          starFibre B hc l beta h R j f q*starFibre B hc l beta h S k g r:=
  ordered_physical_carrier_pair_sum_eq_record_pair_sum B hc h l beta P Q R S hR hS j k f hf g hg
    (fun U V=>if Disjoint U V then 1 else 0)

end WP.V5.Stage1.PhysicalPairs
