import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Window
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pants

/-! The nonleading restriction survives arbitrary reorderings of the very
same genuine physical multicurve, with its actual component groups. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.Stage1.GlobalPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.OrderedPairCut WP.V5.Stage1.CarrierCut WP.V5.Stage1.PairShape
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n r m : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (kappa : Fin r → Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (tau : Fin m → Classes.Primitive l.group) (ti : Function.Injective tau)
  (ts : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (tau i)).axis)
    (Ico 0 (Classes.length l.group (tau i))))
  (td : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (tau i)) (Classes.trace l.group (tau j)))
  (he : MarkedCut.orderedCut l.group kappa = MarkedCut.orderedCut l.group tau)

private theorem eligible_covers_slots {n r : ℕ} {D : MulticurveCutData n r} {M : ℕ}
    {roots : Fin 2 → Fin D.components} (h : PairCutCover.Eligible D M roots) (a : Fin r) :
    D.edgeVertex (a, 0) ∈ ({roots 0, roots 1} : Finset (Fin D.components)) ∨
      D.edgeVertex (a, 1) ∈ ({roots 0, roots 1} : Finset (Fin D.components)) := by
  obtain ⟨b, i, hb⟩ := h.2.2 a
  fin_cases b <;> fin_cases i <;> simp_all

local notation "D" => cutData B hc l kappa hi hs hd beta
local notation "E" => cutData B hc l tau ti ts td beta
local notation "e" => rootEquiv B hc l beta kappa hi hs hd tau ti ts td he

/-- The actual edge enumeration can change without changing the
nonleading pair predicate. The root equivalence keeps the given order. -/
theorem nonleading_pair_eligible_rootEquiv (M : ℕ) (roots : Fin 2 → Fin (D).components) :
    NonleadingPairEligible D M roots ↔ NonleadingPairEligible E M (fun i => e (roots i)) := by
  have hElig := pair_eligible_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he M roots
  have hGenus (a : Fin (D).components) : (D).genus a = (E).genus (e a) :=
    (genus_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he a).symm
  have hDeg (a : Fin (D).components) : slotCount D a = slotCount E (e a) := by
    have hPiece := pieceAt_rootEquiv B hc l beta kappa hi hs hd tau ti ts td he a
    have hh := (pieceAt_boundaries B hc l kappa hi hs hd beta a).symm.trans
      ((congrArg (fun Q : IntrinsicPiece B => Q.model.boundaries) hPiece).trans
        (pieceAt_boundaries B hc l tau ti ts td beta (e a)))
    simpa only [WP.Critical.CutGraphData.degree, Fintype.card_subtype, slotCount] using hh
  have hLeading (h : PairCutCover.Eligible D M roots) :
      cutAllocationLeading D {roots 0, roots 1} ↔
        cutAllocationLeading E {e (roots 0), e (roots 1)} := by
    have hE := eligible_covers_slots (hElig.mp h)
    simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] using
      cutAllocationLeading_of_edge_cover e hGenus hDeg {roots 0, roots 1}
        (eligible_covers_slots h) (by
          simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] using hE)
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨hElig.mp h, (not_congr (hLeading h)).mp hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨hElig.mpr h, (not_congr (hLeading (hElig.mpr h))).mpr hn⟩

end WP.V5.Stage1.GlobalPairWindows
