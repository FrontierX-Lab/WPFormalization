import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairShape
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.OrderedPairCut
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open scoped BigOperators

/-- The genuine source windows retain just the original leading pairs. -/
def leadingWindowPairSum {n : ℕ} (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (beta : Fin n ≃ ParabolicCuspClass l.group)
    (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (q : (Fin k → PSL2) → ℝ≥0∞) {W : ℝ} (s : GlobalPairWindows.AllWindows B W) : ℝ≥0∞ :=
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let D := descriptor B hc l beta s.2
  let child (i : Fin D.components) := actualComponentCoreGroup B hc h l
    (nativeTuple B hc l s.2) (nativeTuple_injective B hc l s.2) (nativeTuple_simple B hc l s.2)
    (nativeTuple_disjoint B hc l s.2) beta i
  ∑' roots : {roots : Fin 2 → Fin D.components // PairCutCover.Eligible D M roots ∧ cutAllocationLeading D {roots 0, roots 1}},
    actualFibre R j f (child (roots.val 0)) * actualFibre S k q (child (roots.val 1))

private theorem finite_sum_indicator {alpha : Type z} [Fintype alpha]
    (P : alpha → Prop) [DecidablePred P] (v : alpha → ℝ≥0∞) :
    (∑ a, if P a then v a else 0) = ∑ a : {a // P a}, v a.val := by
  classical
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (by intro a; simp) v


/-- The leading and nonleading restrictions really partition the same full
original two-child fibre sum before any probability or length integration. -/
theorem original_window_pair_partition {n : ℕ} (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (beta : Fin n ≃ ParabolicCuspClass l.group)
    (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞)
    (q : (Fin k → PSL2) → ℝ≥0∞) {W : ℝ} (s : GlobalPairWindows.AllWindows B W) :
    GlobalPairWindows.windowPairSum B hc h l beta M R S j k f q s =
      leadingWindowPairSum B hc h l beta M R S j k f q s +
        nonleadingWindowPairSum B hc h l beta M R S j k f q s := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let D := descriptor B hc l beta s.2
  let child (i : Fin D.components) := actualComponentCoreGroup B hc h l
    (nativeTuple B hc l s.2) (nativeTuple_injective B hc l s.2) (nativeTuple_simple B hc l s.2)
    (nativeTuple_disjoint B hc l s.2) beta i
  let V (roots : Fin 2 → Fin D.components) :=
    actualFibre R j f (child (roots 0)) * actualFibre S k q (child (roots 1))
  change (∑' rho : {rho // PairCutCover.Eligible D M rho}, V rho.val) =
    (∑' rho : {rho // PairCutCover.Eligible D M rho ∧ cutAllocationLeading D {rho 0, rho 1}}, V rho.val) +
    (∑' rho : {rho // NonleadingPairEligible D M rho}, V rho.val)
  simp only [tsum_fintype]
  calc
    _ = ∑ rho, if PairCutCover.Eligible D M rho then V rho else 0 :=
      (finite_sum_indicator (PairCutCover.Eligible D M) V).symm
    _ = (∑ rho, if PairCutCover.Eligible D M rho ∧ cutAllocationLeading D {rho 0, rho 1}
        then V rho else 0) +
      ∑ rho, if NonleadingPairEligible D M rho then V rho else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro rho _
      by_cases he : PairCutCover.Eligible D M rho <;>
        by_cases hL : cutAllocationLeading D {rho 0, rho 1} <;>
        simp [NonleadingPairEligible, he, hL]
    _ = _ := congrArg₂ (fun x y : ℝ≥0∞ => x+y)
      (finite_sum_indicator (fun rho => PairCutCover.Eligible D M rho ∧
        cutAllocationLeading D {rho 0, rho 1}) V)
      (finite_sum_indicator (NonleadingPairEligible D M) V)

end WP.V5.Stage1.PairShape

namespace WP.V5.Stage1.GlobalPairWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} {g n : ℕ}
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group) (hstable : WP.Stable g n)



/-- The original rank-normalized physical Window expansion, retaining the
leading ordered pairs. Its physical window and root budget are the same
as for `originalDisjointPairSum`. -/
def originalLeadingDisjointWindowSum (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (2 * (DisjointSourceWindow.pairRootCap R S j k + 2) + 1),
    (r.factorial : ℝ≥0∞)⁻¹ *
      ∑' sigma : Window (A.model g n X) r (DisjointSourceWindow.pairCurveWindow R S j k),
        PairShape.leadingWindowPairSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hstable X) (chosenSourceLift (A.model g n X).surface) (beta X)
          (DisjointSourceWindow.pairRootCap R S j k) R S j k f q ⟨r, sigma⟩

variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

/-- The original leading window sum on the certified WP lift. -/
def originalWPLeadingDisjointWindowSum (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : (Fin k → PSL2) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ r ∈ Finset.range (2 * (DisjointSourceWindow.pairRootCap R S j k + 2) + 1),
    (r.factorial : ℝ≥0∞)⁻¹ *
      ∑' sigma : Window (A.model g n X) r (DisjointSourceWindow.pairCurveWindow R S j k),
        PairShape.leadingWindowPairSum (A.model g n X) (hcA g n X)
          (SB.regularity g n hstable X) (chosenWPLift W0 g n hstable X)
          (WP.V5.RawFibre.sourceCuspEquivAtWPLift W0 g n hstable X)
          (DisjointSourceWindow.pairRootCap R S j k) R S j k f q ⟨r, sigma⟩

/-- Exact WP disintegration of the physical leading sum at finite genus,
with the original ordered roots and actual edge-length Jacobian. -/
theorem original_leading_disjoint_window_wp_formula
    (hLabels : SourceLabelsAgree A hcA beta W0 hstable)
    (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (originalLeadingDisjointWindowSum (SB:=SB) A hcA beta hstable R S j k f q) ∧
    (∫⁻X,originalLeadingDisjointWindowSum (SB:=SB) A hcA beta hstable R S j k f q X
        ∂G.wpMeasure g n (fun _=>0))=
      ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
        ∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹*
          ∫⁻x : PositiveLengths r in {x|∀e,x.val e≤DisjointSourceWindow.pairCurveWindow R S j k},
            (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
              OrderedPairCut.pairStratumObservable W0 S0 (T.cut o) (T.cut_stable o)
                true (DisjointSourceWindow.pairRootCap R S j k) R S j k f hf q hq ⟨x,Y⟩
                ∂pieceWP (G:=G) (T.cut o) x.val)*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure:=
  original_pair_stratum_window_wp_formula A T hcA beta hstable W0 S0
    hLabels h11 h20 true R S j k f hf q hq

/-- The two physical cut strata account for every term of the
original ordered pair statistic, including identical length and degree caps. -/
theorem original_disjoint_pair_window_partition (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (j k : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k → PSL2) → ℝ≥0∞) (hq : Measurable q)
    (X : G.Moduli g n (fun _ => 0)) :
    originalDisjointPairSum (SB := SB) A hcA hstable R S j k f q X =
      originalLeadingDisjointWindowSum (SB := SB) A hcA beta hstable R S j k f q X +
        originalNonleadingDisjointWindowSum (SB := SB) A hcA beta hstable R S j k f q X := by
  let SP := FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface)
  have he := DisjointSourceWindow.original_disjoint_pair_finite_window_expansion
    (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
    (chosenSourceLift (A.model g n X).surface) (beta X) R S j k f q SP SP hR hS hf hq
  change originalDisjointPairSum (SB := SB) A hcA hstable R S j k f q X = _ at he
  rw [he]
  unfold originalLeadingDisjointWindowSum originalNonleadingDisjointWindowSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_add, ← ENNReal.tsum_add]
  apply congrArg (fun z : ℝ≥0∞ => (r.factorial : ℝ≥0∞)⁻¹ * z)
  exact tsum_congr (fun s => PairShape.original_window_pair_partition _ _ _ _ _ _ R S j k f q ⟨r,s⟩)

end WP.V5.Stage1.GlobalPairWP
