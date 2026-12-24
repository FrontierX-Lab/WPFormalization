import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Classes
import Papers.WP.Proof.RandomGeometry.V5BCNative.QInfiniteRealization.LawSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ReviewedGraftGeometry.Actual

/-! The original q-star geometry on its genuine measurable support.
Classical choice selects only the already supplied deterministic realization;
its class is independent of choice and Borel WITHOUT an R-measurability field. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Brownian.BC.InfiniteAreaClassLaw
open MeasureTheory Set Common VertexRoot GraftRealizationProposal QInfiniteRealization
open ReviewedGraftGeometry InfiniteGraftBorel GraftQuotientBallTransfer GraftAtlasUnique
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.MeasuredGeometry

abbrev SupportedSeed := {d : InfiniteStarSeed // SeedSupport d}

abbrev SupportedRealizations :=
  ∀ d : SupportedSeed,GraftDevelopingRealization (infiniteGraftedData d.val)

theorem supportedRealizations_nonempty : Nonempty SupportedRealizations := by
  classical
  exact ⟨fun d => (actual_infinite_graft_realization d.val
    d.property.1 d.property.2.1 d.property.2.2).choose⟩

theorem supportedRealization_not_cofinite (R : SupportedRealizations) (d : SupportedSeed) :
    ¬IsCofinite (actualGraftGroup (R d).atlas (R d).holonomy) :=
  actual_infinite_graft_not_cofinite d.val (R d)

theorem supportedRealization_area (R : SupportedRealizations) (d : SupportedSeed) :
    area (actualGraftGroup (R d).atlas (R d).holonomy) univ=∞ :=
  (R d).area_mass.trans (actual_infinite_graft_area d.val (R d).regular)

def supportedGraftClass (R : SupportedRealizations) (d : SupportedSeed) : ProperGHP :=
  toProperGHP (graftProper (infiniteGraftedData d.val) (R d))

@[fun_prop] theorem measurable_supportedGraftClass (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) : Measurable (supportedGraftClass R) :=
  measurable_actualGraftClass_family C (fun d : SupportedSeed => d.val)
    measurable_subtype_coe R

theorem supportedGraftClass_eq_native (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (d : SupportedSeed)
    (E : GraftDevelopingRealization (infiniteGraftedData d.val)) :
    supportedGraftClass R d=nativeClass C d.val E := by
  rw [supportedGraftClass,graftClass_eq_native C]
  unfold nativeClass
  rw [actual_graft_group_unique (R d) E]

theorem supportedGraftClass_eq_any (C : QuotientClassicalGeometry)
    (R : SupportedRealizations) (d : SupportedSeed)
    (E : GraftDevelopingRealization (infiniteGraftedData d.val)) :
    supportedGraftClass R d=toProperGHP (graftProper (infiniteGraftedData d.val) E) := by
  rw [graftClass_eq_native C]
  exact supportedGraftClass_eq_native C R d E

theorem supportedGraftClass_independent (C : QuotientClassicalGeometry)
    (R E : SupportedRealizations) : supportedGraftClass R=supportedGraftClass E := by
  funext d
  exact supportedGraftClass_eq_any C R d (E d)

end WP.V5.Brownian.BC.InfiniteAreaClassLaw
