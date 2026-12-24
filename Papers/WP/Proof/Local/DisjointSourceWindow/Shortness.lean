import Papers.WP.Proof.Local.PhysicalPairCut.AllCatalogues
import Papers.WP.Proof.Local.NativeRootBudget.Nonzero

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.DisjointSourceWindow
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CarrierCut
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
   (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)


variable (P Q : SupportingPieceClassics B hc)


open WP.V5.Stage1.PhysicalPairCut


/-- The exact max of the two existing actual frame-window type budgets. -/
def pairRootCap (R S : ℝ) (j k : ℕ) : ℕ:=
  max (WP.V5.NativeRootBudget.rootCap R j) (WP.V5.NativeRootBudget.rootCap S k)

/-- The exact max of the two existing source physical short-curve windows. -/
def pairCurveWindow (R S : ℝ) (j k : ℕ) : ℝ:=
  max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) (4*S*(2*(k:ℝ)+(2*(k:ℝ))^2))

include beta in
/-- Actual ORIGINAL physical activity internally supplies shortness for
its complete physical boundary catalogue. No recording-range premise occurs. -/
theorem physical_carrier_catalogue_short_of_nonzero (R : ℝ) (hR : 0≤R)
    (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (Y : CarrierImage B hc P) (hn : physicalCarrierFibre B hc h P R j f Y≠0) :
    boundaryCatalogue B (normalizedPiece B hc l P Y)⊆
      B.curves.short (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)):=by
  let a:=carrierRecord B hc l beta P Y
  have ha : starFibre B hc l beta h R j f a≠0:=by
    change carrierNativeFibre B hc h l beta P R j f Y≠0
    rw [carrierNativeFibre_eq_physical B hc h l beta P R j f hf Y]
    exact hn
  exact contributing_record_short B hc h l beta a P R hR j f hf ha

include beta in
/-- Two ORIGINAL nonzero physical factors give the SAME full union
catalogue in one R,S,j,k-only window, before any WP integration. -/
theorem nonzero_pair_union_catalogue_short (hR : 0≤R) (hS : 0≤S)
    (hf : Measurable f) (hq : Measurable q)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (hn : physicalProduct B hc h P Q R S j k f q YZ≠0) :
    boundaryCatalogue B (normalizedPiece B hc l P YZ.1)∪
      boundaryCatalogue B (normalizedPiece B hc l Q YZ.2)⊆
        B.curves.short (pairCurveWindow R S j k):=by
  have hY : physicalCarrierFibre B hc h P R j f YZ.1≠0:=by
    intro hz
    exact hn (by simp only [physicalProduct,hz,zero_mul])
  have hZ : physicalCarrierFibre B hc h Q S k q YZ.2≠0:=by
    intro hz
    exact hn (by simp only [physicalProduct,hz,mul_zero])
  have hy:=physical_carrier_catalogue_short_of_nonzero B hc h l beta P R hR j f hf YZ.1 hY
  have hz:=physical_carrier_catalogue_short_of_nonzero B hc h l beta Q S hS k q hq YZ.2 hZ
  intro gamma hm
  apply (B.curves.mem_short _ _).mpr
  obtain hm|hm:=Finset.mem_union.mp hm
  · exact ((B.curves.mem_short _ _).mp (hy hm)).trans (le_max_left _ _)
  · exact ((B.curves.mem_short _ _).mp (hz hm)).trans (le_max_right _ _)

end WP.V5.Stage1.DisjointSourceWindow
