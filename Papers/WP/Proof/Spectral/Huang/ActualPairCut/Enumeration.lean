import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Actual
import Papers.WP.Proof.Local.GlobalPairWindows.WindowFactorial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal BigOperators
namespace WP.V5.AHPairCut
open WP.V5.Stage1.GlobalPairWindows WP.V5.Stage1
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- Literal nonnegative ordered-root AH product on a genuine cut.
Clipping is per factor here; equality to the original real pair sum is
proved only for genuinely nonnegative tests in the next source. -/
def nativePairOrbitalSum {k:ℕ}
    (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
    (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ):ℝ≥0∞:=
  ∑'roots:{roots:Fin 2→Fin (cutData B hc l kappa hi hs hd beta).components//
      PairCutCover.Eligible (cutData B hc l kappa hi hs hd beta) Mcap roots},
    ENNReal.ofReal (pieceOrbital (pieceAt B hc l kappa hi hs hd beta (roots.val 0)) f T)*
      ENNReal.ofReal (pieceOrbital (pieceAt B hc l kappa hi hs hd beta (roots.val 1)) q S)

/-- Same physical catalogue, all its actual components and all ordered
eligible pairs. No one-root star hypothesis is used. -/
def cataloguePairOrbitalSum {W:ℝ} (F:ShortCatalogue B W)
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ):ℝ≥0∞:=
  nativePairOrbitalSum B hc l beta (nativeEdges B hc l F.val)
    (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1)
    (nativeEdges_disjoint B hc l F.val F.property.2.2) Mcap f q T S

def windowPairOrbitalSum {W:ℝ} (s:Window B r W)
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ):ℝ≥0∞:=
  nativePairOrbitalSum B hc l beta (nativeTuple B hc l s) (nativeTuple_injective B hc l s)
    (nativeTuple_simple B hc l s) (nativeTuple_disjoint B hc l s) Mcap f q T S

variable {W:ℝ} (F:ShortCatalogue B W)

/-- Whole actual intrinsic-piece equality transports each literal AH value,
not merely equal genus tags, groups or numerical masses. Both ordered roots
are transported by the same actual cut-set component equivalence. -/
theorem catalogue_window_orbital_pair
    (s:{s:Window B r W//windowCatalogue B s=F.val}) (Mcap:ℕ)
    (roots:{roots:Fin 2→Fin
      (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
        (nativeEdges_simple B hc l F.val F.property.2.1)
        (nativeEdges_disjoint B hc l F.val F.property.2.2) beta).components//
      PairCutCover.Eligible
        (cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
          (nativeEdges_simple B hc l F.val F.property.2.1)
          (nativeEdges_disjoint B hc l F.val F.property.2.2) beta) Mcap roots})
    (f q:ℝ→ℝ) (T S:ℝ):
    ENNReal.ofReal (pieceOrbital
      (pieceAt B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
        (nativeEdges_simple B hc l F.val F.property.2.1)
        (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 0)) f T)*
    ENNReal.ofReal (pieceOrbital
      (pieceAt B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
        (nativeEdges_simple B hc l F.val F.property.2.1)
        (nativeEdges_disjoint B hc l F.val F.property.2.2) beta (roots.val 1)) q S)=
    ENNReal.ofReal (pieceOrbital
      (piece B hc l beta s.val ((windowPairEquiv B hc l beta F s Mcap roots).val 0)) f T)*
    ENNReal.ofReal (pieceOrbital
      (piece B hc l beta s.val ((windowPairEquiv B hc l beta F s Mcap roots).val 1)) q S):=by
  apply congrArg₂ (fun x y:ℝ≥0∞=>x*y)
  · exact congrArg (fun Q:IntrinsicPiece B=>ENNReal.ofReal (pieceOrbital Q f T))
      (pieceAt_rootEquiv B hc l beta (nativeEdges B hc l F.val)
        (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1)
        (nativeEdges_disjoint B hc l F.val F.property.2.2)
        (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
        (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
        (catalogue_window_cut_eq B hc l F s) (roots.val 0))
  · exact congrArg (fun Q:IntrinsicPiece B=>ENNReal.ofReal (pieceOrbital Q q S))
      (pieceAt_rootEquiv B hc l beta (nativeEdges B hc l F.val)
        (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1)
        (nativeEdges_disjoint B hc l F.val F.property.2.2)
        (nativeTuple B hc l s.val) (nativeTuple_injective B hc l s.val)
        (nativeTuple_simple B hc l s.val) (nativeTuple_disjoint B hc l s.val)
        (catalogue_window_cut_eq B hc l F s) (roots.val 1))

/-- Exact variable-weight reindex of ALL eligible actual AH pairs over
one physical catalogue. No counting majorant or root exchange is inserted. -/
theorem window_pair_orbital_eq_catalogue
    (s:{s:Window B r W//windowCatalogue B s=F.val})
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ):
    windowPairOrbitalSum B hc l beta s.val Mcap f q T S=
      cataloguePairOrbitalSum B hc l beta F Mcap f q T S:=by
  unfold windowPairOrbitalSum cataloguePairOrbitalSum nativePairOrbitalSum
  let e:=windowPairEquiv B hc l beta F s Mcap
  let V (roots:{roots:Fin 2→Fin (descriptor B hc l beta s.val).components//
      PairCutCover.Eligible (descriptor B hc l beta s.val) Mcap roots}):ℝ≥0∞:=
    ENNReal.ofReal (pieceOrbital (piece B hc l beta s.val (roots.val 0)) f T)*
      ENNReal.ofReal (pieceOrbital (piece B hc l beta s.val (roots.val 1)) q S)
  have hh:=e.tsum_eq V
  apply hh.symm.trans
  apply tsum_congr
  intro roots
  exact (catalogue_window_orbital_pair B hc l beta F s Mcap roots f q T S).symm

end WP.V5.AHPairCut
