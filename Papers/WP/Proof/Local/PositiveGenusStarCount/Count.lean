import Papers.WP.Proof.Local.PositiveGenusStarCount.Weights

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveStarCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.BoundedCodes WP.V5.CutFullSupport
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.Stage1.TrueCutRecording
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.LabelledPositiveCount WP.V5.RawFibre

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ}
  (beta : Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)

theorem starGraphIndex_valid {K M : ℕ} {W : ℝ}
    (q : PositiveStars B hc l beta K M W) : Valid (starGraphIndex B hc l beta q) := by
  let D:=starDescriptor B hc l beta q.val
  have hconn : D.ConnectedWithin Finset.univ:=star_connected B hc l beta q.val W q.property.2.1
  have hstar : ∀e,D.edgeVertex (e,0)=q.val.root ∨ D.edgeVertex (e,1)=q.val.root := by
    intro e
    obtain ⟨b,hb⟩:=q.val.allIncident e
    fin_cases b <;> tauto
  have hstable : Stable (D.genus q.val.root)
      ((descriptorSkeleton D).degree q.val.root+CutGraphData.cuspCount D q.val.root) := by
    let sigma:=starWindow B hc l beta q.val W q.property.2.1
    have ht:=WP.V5.Stage1.OriginalMarkedCut.cut_stable B hc l
      (nativeTuple B hc l sigma) (nativeTuple_injective B hc l sigma)
      (nativeTuple_simple B hc l sigma) (nativeTuple_disjoint B hc l sigma) beta q.val.root
    change Stable (D.genus q.val.root) (D.boundaryCount q.val.root) at ht
    rw [CutGraphData.boundaryCount_eq] at ht
    have hdegree : (descriptorSkeleton D).degree q.val.root=CutGraphData.degree D q.val.root:=rfl
    simpa only [hdegree,Nat.add_comm] using ht
  change D.ConnectedWithin Finset.univ ∧ _ ∧ _ ∧ _
  exact ⟨hconn,hstar,q.property.2.2.1,hstable⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ} (hs : Stable g n)

theorem positiveStar_one_le_window_weight (K M : ℕ) (W : ℝ)
    (X : G.Moduli g n (fun _=>0))
    (hlarge : 2*(M+K+1)+(K+1)+16≤g)
    (q : PositiveStars (A.model g n X) (hcA g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) K M W) :
    1≤actualWindowWeight W0 T hs
      (starWindowKey (A.model g n X) (hcA g n X)
        (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) q).1 W X
      (starWindowKey (A.model g n X) (hcA g n X)
        (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) q).2 := by
  let B:=A.model g n X
  let l:=WP.V5.Stage1.CoherentLift.chosenSourceLift B.surface
  let beta:=sourceCuspEquiv W0 g n hs X
  let D:=starDescriptor B (hcA g n X) l beta q.val
  exact one_le_actualWindowWeight_of_realization W0 T hs
    (starGraphIndex B (hcA g n X) l beta q)
    (starGraphIndex_valid B (hcA g n X) l beta q) hlarge W X
    (starWindow B (hcA g n X) l beta q.val W q.property.2.1)
    (descriptorIdentityRealization D) rfl (cutCuspHistogram_eq_card D.cuspVertex q.val.root)

/-- Counts ALL bounded positive actual records with multiplicity. The proof
uses an injective key into labelled graph indices AND actual Windows;
individual bounds by the total count are not summed. -/
theorem actual_positive_star_count_le_all_graph_count (K M : ℕ) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) (hlarge : 2*(M+K+1)+(K+1)+16≤g) :
    (∑'_q : PositiveStars (A.model g n X) (hcA g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) K M W,(1:ℝ≥0∞))≤
      actualAllPositiveGraphCount W0 T hs K M W X := by
  let key:=starWindowKey (A.model g n X) (hcA g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
    (sourceCuspEquiv W0 g n hs X) (K:=K) (M:=M) (W:=W)
  let wt : (Σi : GraphIndex K M,Window (A.model g n X) i.1.val W)→ℝ≥0∞:=
    fun t=>actualWindowWeight W0 T hs t.1 W X t.2
  calc
    _≤∑'q,wt (key q):=ENNReal.tsum_le_tsum (fun q=>
      positiveStar_one_le_window_weight W0 T hs K M W X hlarge q)
    _≤∑'t,wt t:=ENNReal.tsum_comp_le_tsum_of_injective
      (starWindowKey_injective _ _ _ _) wt
    _=actualAllPositiveGraphCount W0 T hs K M W X:=
      (actualAllPositiveGraphCount_eq_tsum_weight W0 T hs K M W X).symm

end WP.V5.Local.PositiveStarCount
