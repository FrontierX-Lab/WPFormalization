import Papers.WP.Proof.Local.PositiveGenusStarCount.Index

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveStarCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.AnchoredLeading
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.LabelledPositiveCount WP.V5.Local.PositiveCutCount WP.V5.RawFibre
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ} (hs : Stable g n)

/-- Weight of ONE actual ordered Window at ONE full labelled graph index.
The complete numerical catalogue, including original cusp labels, is retained. -/
def actualWindowWeight {K M : ℕ} (i : GraphIndex K M) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) (sigma : Window (A.model g n X) i.1.val W) : ℝ≥0∞ :=
  if Valid i then
    ∑o∈rootedClassSet T (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i)
      (fun _=>graphCusps i) (g:=g) (n:=n),
      if Nonempty ((descriptor (A.model g n X) (hc g n X)
        (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) sigma).Isomorphism (T.cut o.val))
      then 1 else 0
  else 0

theorem actualPositiveGraphTerm_eq_tsum_weight {K M : ℕ} (i : GraphIndex K M)
    (W : ℝ) (X : G.Moduli g n (fun _=>0)) :
    actualPositiveGraphTerm W0 T hs i W X=
      ∑'sigma,actualWindowWeight W0 T hs i W X sigma := by
  unfold actualPositiveGraphTerm actualWindowWeight
  by_cases hi : Valid i
  · simp only [ite_eq_left hi]
    unfold actualGraphBoxCount actualClassSubsetCount trueShapeLengthSum
    exact (Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)).symm
  · simp only [ite_eq_right hi,tsum_zero]

theorem actualAllPositiveGraphCount_eq_tsum_weight (K M : ℕ)
    (W : ℝ) (X : G.Moduli g n (fun _=>0)) :
    actualAllPositiveGraphCount W0 T hs K M W X=
      ∑'t : (Σi : GraphIndex K M,Window (A.model g n X) i.1.val W),
        actualWindowWeight W0 T hs t.1 W X t.2 := by
  rw [ENNReal.tsum_sigma']
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact actualPositiveGraphTerm_eq_tsum_weight W0 T hs i W X

/-- The SAME realization contributes one unit at its actual Window, before
summing over Windows; this is stronger than a bound by the total count. -/
theorem one_le_actualWindowWeight_of_realization {K M : ℕ} (i : GraphIndex K M)
    (hi : Valid i) (hlarge : 2*(M+K+1)+(K+1)+16≤g)
    (W : ℝ) (X : G.Moduli g n (fun _=>0))
    (sigma : Window (A.model g n X) i.1.val W)
    (R : (graphSkeleton i).Realization (descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma))
    (hRoot : R.genus (graphRoot i)=graphGenus i)
    (hCusps : cutCuspHistogram R.cusps (graphRoot i)=graphCusps i) :
    1≤actualWindowWeight W0 T hs i W X sigma := by
  obtain ⟨o,hIso,_⟩:=exists_unique_catalogue A T hc X (sourceCuspEquiv W0 g n hs X) sigma
  let R' : (graphSkeleton i).Realization (T.cut o):=
    realizationOfIsomorphism _ R.genus R.cusps (hIso.some.symm.trans R.isomorphism)
  have hgR : R'.genus=R.genus:=realizationOfIsomorphism_genus _ _ _ _
  have hcR : R'.cusps=R.cusps:=realizationOfIsomorphism_cusps _ _ _ _
  have hr : ∀c∈({graphRoot i}:Finset _),R'.genus c=graphGenus i := by
    simpa only [hgR,Finset.mem_singleton,forall_eq] using hRoot
  let ro : RootedOrbits T (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i)
      (g:=g) (n:=n):=⟨o,⟨R',hr⟩⟩
  have hthreshold : 2*genusDeficit i.1.val i.2.1.val {graphRoot i}
      (fun _=>graphGenus i)+(Finset.univ\{graphRoot i}).card+16≤g :=
    (bounded_genus_threshold (graphSkeleton i) (graphRoot i) (graphGenus i)
      (by have:=i.1.isLt;omega) (by have:=i.2.1.isLt;omega)
      (by have:=i.2.2.2.1.isLt;exact Nat.le_of_lt_succ this)).trans hlarge
  have hro : ro∈rootedClassSet T (graphSkeleton i) {graphRoot i}
      (fun _=>graphGenus i) (fun _=>graphCusps i):=
    (rootedClassSet_mem_iff_realization T _ _ _ hi.1 (Finset.singleton_nonempty _)
      hthreshold _ ro).mpr ⟨R',hr,by
        simpa only [hcR,Finset.mem_singleton,forall_eq] using hCusps⟩
  unfold actualWindowWeight
  rw [ite_eq_left hi]
  have hsummand : (1:ℝ≥0∞)≤
      if Nonempty ((descriptor (A.model g n X) (hc g n X)
        (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) sigma).Isomorphism (T.cut ro.val))
      then 1 else 0 := by rw [ite_eq_left hIso]
  exact hsummand.trans (Finset.single_le_sum
    (f:=fun o : RootedOrbits T (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i) =>
      if Nonempty ((descriptor (A.model g n X) (hc g n X)
        (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) sigma).Isomorphism (T.cut o.val))
      then (1:ℝ≥0∞) else 0) (fun _ _=>bot_le) hro)

end WP.V5.Local.PositiveStarCount
