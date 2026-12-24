import Papers.WP.Proof.Local.LabelledPositiveGenusCount.Recording

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.LabelledPositiveCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CarrierCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.RawFibre

/-- The descriptor's OWN edge labels and BOTH original germs. -/
def descriptorSkeleton {n r : ℕ} (D : MulticurveCutData n r) : CutSkeleton r D.components :=
  ⟨D.edgeVertex⟩

def descriptorIdentityRealization {n r : ℕ} (D : MulticurveCutData n r) :
    (descriptorSkeleton D).Realization D where
  vertices:=Equiv.refl _
  flip:=fun _=>false
  edge_eq _ _:=rfl

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ} (hs : Stable g n)

/-- An actual descriptor with bounded positive root type and all original
edges incident to that root is counted directly. Connectedness, root stability,
component bound, numeric class and all labels are produced internally. -/
theorem actual_descriptor_positive_root_counted
    (K M : ℕ) (W : ℝ) (X : G.Moduli g n (fun _=>0))
    (sigma : Window (A.model g n X) r W)
    (c : Fin (descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma).components)
    (hStar : ∀e,(descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma).edgeVertex (e,0)=c ∨
      (descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma).edgeVertex (e,1)=c)
    (hr : r≤K)
    (hpos : 0<(descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma).genus c)
    (hh : (descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma).genus c≤M)
    (ha : CutGraphData.cuspCount (descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma) c≤M)
    (hlarge : 2*(M+K+1)+(K+1)+16≤g) :
    1≤actualAllPositiveGraphCount W0 T hs K M W X := by
  let D:=descriptor (A.model g n X) (hc g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
    (sourceCuspEquiv W0 g n hs X) sigma
  let S:=descriptorSkeleton D
  let R:=descriptorIdentityRealization D
  have hconn : D.ConnectedWithin Finset.univ:=descriptor_connected _ _ _ _ _
  have hS : S.Connected:=hconn
  have hstable : Stable (D.genus c) (S.degree c+CutGraphData.cuspCount D c) := by
    have ht:=WP.V5.Stage1.OriginalMarkedCut.cut_stable
      (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (nativeTuple _ _ _ sigma) (nativeTuple_injective _ _ _ sigma)
      (nativeTuple_simple _ _ _ sigma) (nativeTuple_disjoint _ _ _ sigma)
      (sourceCuspEquiv W0 g n hs X) c
    change Stable (D.genus c) (D.boundaryCount c) at ht
    rw [CutGraphData.boundaryCount_eq] at ht
    have hdegree : S.degree c=CutGraphData.degree D c:=rfl
    simpa only [hdegree,Nat.add_comm] using ht
  exact actual_bounded_labelled_window_counted W0 T hs K M S hS c hStar
    (D.genus c) (CutGraphData.cuspCount D c) hpos hstable hr
    ((connected_components_le D hconn).trans (Nat.add_le_add_right hr 1)) hh ha hlarge
    W X sigma R rfl (cutCuspHistogram_eq_card D.cuspVertex c)

end WP.V5.Local.LabelledPositiveCount
