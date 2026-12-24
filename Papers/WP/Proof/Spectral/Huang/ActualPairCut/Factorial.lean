import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Enumeration
import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Nonnegative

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
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group) {W : ℝ} (F : ShortCatalogue B W)

/-- Actual AH edge-enumeration factorial. Roots remain ORDERED; neither
an extra 1/2 nor any slot factorial or cut automorphism factor is introduced.
This is true for arbitrary signed tests with per-factor NN clipping, and
includes the literal empty catalogue. -/
theorem actual_orbital_pair_edge_factorial
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ):
    (∑'s:WindowsOverCatalogue B F,
      windowPairOrbitalSum B hc l beta s.val Mcap f q T S)=
      (F.val.card.factorial:ℝ≥0∞)*cataloguePairOrbitalSum B hc l beta F Mcap f q T S:=by
  simp_rw [window_pair_orbital_eq_catalogue B hc l beta F]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.card_eq_fintype_card,show Nat.card (WindowsOverCatalogue B F)=F.val.card.factorial from
      actual_window_catalogue_fibre_card B F rfl]

/-- Only after true nonnegativity of BOTH tests are the independent clips
identified with the original real whole pair sum. No signed clip/sum
exchange is used. All repetitions and the actual source measure remain. -/
theorem window_pair_orbital_eq_ofReal (s:Window B r W)
    (Mcap:ℕ) (f q:ℝ→ℝ) (T S:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    windowPairOrbitalSum B hc l beta s Mcap f q T S=
      ENNReal.ofReal (∑roots:Fin 2→Fin (descriptor B hc l beta s).components,
        if PairCutCover.Eligible (descriptor B hc l beta s) Mcap roots then
          pieceOrbital (piece B hc l beta s (roots 0)) f T*
            pieceOrbital (piece B hc l beta s (roots 1)) q S else 0):=by
  have hfn(c:Fin (descriptor B hc l beta s).components):
      0≤pieceOrbital (piece B hc l beta s c) f T:=
    WP.V5.OrbitalOrderedNN.literal_orbital_nonnegative _ _ f T hf
  have hqn(c:Fin (descriptor B hc l beta s).components):
      0≤pieceOrbital (piece B hc l beta s c) q S:=
    WP.V5.OrbitalOrderedNN.literal_orbital_nonnegative _ _ q S hq
  unfold windowPairOrbitalSum nativePairOrbitalSum
  let V (roots:Fin 2→Fin (descriptor B hc l beta s).components):ℝ≥0∞:=
    ENNReal.ofReal (pieceOrbital (piece B hc l beta s (roots 0)) f T)*
      ENNReal.ofReal (pieceOrbital (piece B hc l beta s (roots 1)) q S)
  have ht:=tsum_subtype {roots:Fin 2→Fin (descriptor B hc l beta s).components|
    PairCutCover.Eligible (descriptor B hc l beta s) Mcap roots} V
  apply ht.trans
  rw [tsum_fintype]
  change (∑roots:Fin 2→Fin (descriptor B hc l beta s).components,
    if PairCutCover.Eligible (descriptor B hc l beta s) Mcap roots then V roots else 0)=_
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro roots _hroots
    by_cases he:PairCutCover.Eligible (descriptor B hc l beta s) Mcap roots
    · simp only [he,ite_true]
      exact (ENNReal.ofReal_mul (hfn (roots 0))).symm
    · simp only [he,ite_false,ENNReal.ofReal_zero]
  · intro roots _hroots
    split_ifs
    · exact mul_nonneg (hfn (roots 0)) (hqn (roots 1))
    · exact le_refl 0

end WP.V5.AHPairCut
