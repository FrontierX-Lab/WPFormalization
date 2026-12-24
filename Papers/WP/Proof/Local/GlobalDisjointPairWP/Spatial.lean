import Papers.WP.Proof.Local.GlobalDisjointPairWP.Partition

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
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


/-- The ORIGINAL physical disjoint carrier pair NN statistic on the
actual source surface, using the unique already-proved actual minimal
support creator. No arbitrary carrier decoder or statistical field occurs. -/
def originalDisjointPairSum (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞:=by
  let SP:=FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface)
  exact ∑'Y : CarrierImage (A.model g n X) (hcA g n X) SP,
    ∑'Z : CarrierImage (A.model g n X) (hcA g n X) SP,
      if Disjoint Y.val Z.val then
        physicalCarrierFibre (A.model g n X) (hcA g n X) (SB.regularity g n hstable X) SP R j f Y*
          physicalCarrierFibre (A.model g n X) (hcA g n X) (SB.regularity g n hstable X) SP S k q Z else 0

/-- The actual finite source decomposition is partitioned over the
original numerical T.cut classes once. All source cut windows and root
caps are produced internally from the TWO actual physical frame windows. -/
theorem original_disjoint_pair_classified_finite_expansion (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) (X : G.Moduli g n (fun _=>0)) :
    originalDisjointPairSum (SB:=SB) A hcA hstable R S j k f q X=
      ∑r∈Finset.range (2*(DisjointSourceWindow.pairRootCap R S j k+2)+1),(r.factorial : ℝ≥0∞)⁻¹*
        ∑o : T.Orbit g n r,PairShape.classifiedWindowPairSum (SB:=SB) A hcA (T.cut o)
          (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
          (DisjointSourceWindow.pairRootCap R S j k) R S j k f q X:=by
  let SP:=FinitePrimitive.originalSupportingPieces (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface)
  have he:=DisjointSourceWindow.original_disjoint_pair_finite_window_expansion
    (A.model g n X) (hcA g n X) (SB.regularity g n hstable X)
    (chosenSourceLift (A.model g n X).surface) (beta X) R S j k f q SP SP hR hS hf hq
  change originalDisjointPairSum (SB:=SB) A hcA hstable R S j k f q X=_ at he
  exact he.trans (Finset.sum_congr rfl (fun r _hr=>congrArg
    (fun v : ℝ≥0∞=>(r.factorial : ℝ≥0∞)⁻¹*v)
      (actual_pair_window_catalogue_partition (SB:=SB) A T hcA
        (DisjointSourceWindow.pairCurveWindow R S j k) beta hstable
        (DisjointSourceWindow.pairRootCap R S j k) R S j k f q X)))

end WP.V5.Stage1.GlobalPairWP
