import Papers.WP.Proof.RandomGeometry.V5BCNative.RecordRootSupport.RestoreLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentColors.InteriorAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutGlobalSupport.Probe
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPatchUniqueness.Children
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0UncutRoot.Geometry

/-! OWN exact original-root support of the literal first-cut probe candidate.
The finite probe is used only to read its fixed root patch, never as the
actual finite law or a replacement for its complete saved descendants. -/
noncomputable section
namespace WP.V5.Brownian.BC.RecordRootSupport
open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentOriginal
open ComponentColors TerminalPort FirstCut CutGlobalSupport RootPatchUniqueness P0UncutRoot
open WP.V5.Brownian.BC.Geometry

theorem allPositive_graft (h : ℕ) (p : PrefixData h) (T : AngleTree) (hT : allPositive T)
    (hp : ∀ j,0<finiteType (p j) ∧ 0<continuationType (p j) ∧
      finiteType (p j)+continuationType (p j)<Real.pi ∧
      StrictAdmissible (finiteType (p j)) (sideTree (p j)).1 (sideTree (p j)).2) :
    allPositive (graftPrefix h p T) := by
  induction h with
  | zero => exact hT
  | succ h ih =>
    have hs := hp 0
    have hside := strict_decode_allPositive (sideTree (p 0)).1 (finiteType (p 0)) (sideTree (p 0)).2 hs.2.2.2
    have hrest := ih (fun j => p j.succ) (fun j => hp j.succ)
    rw [graftPrefix_succ]
    cases hb : (p 0).1 <;> simp only [hb,Bool.false_eq_true,ite_false,ite_true,spineAngles]
    · exact ⟨⟨hs.1,hs.2.1,hs.2.2.1⟩,hside,hrest⟩
    · exact ⟨⟨hs.2.1,hs.1,by linarith [hs.2.2.1]⟩,hrest,hside⟩

theorem probe_allPositive (w : Spine 0) (i : ℕ) : allPositive (probeTree w i) := by
  apply allPositive_graft (i+2) (takePrefix (i+2) w.val) .nil trivial
  intro j
  have h := w.property j.val
  exact ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩

theorem probe_incoming_iff (w : Spine 0) (i : ℕ) :
    incomingNonobtuse (probeTree w i) ↔ incomingCut w :=
  (FirstHalfFactor.graft_incoming (i+1) (takePrefix (i+2) w.val) .nil).trans
    (incomingCut_numeric w).symm

/-- Same actual full root component, exact original addresses, angles and
inherited root-zero labels. No pruning/law identification is a premise. -/
theorem probe_uncut_actualRootPatch (w : Spine 0) (i : ℕ)
    (hc : CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i)) (spineVertex w (i+1)) 0)
    (hn : ¬incomingCut w) : ActualRootPatch w (rootHeadSeed (probeTree w i)) := by
  let T := probeTree w i
  let p := rootHeadSeed T
  have hT : allPositive T := probe_allPositive w i
  have hnot : ¬incomingNonobtuse T := fun h => hn ((probe_incoming_iff w i).mp h)
  have hred : rootHeadIncomingRed T=true := by
    simpa only [rootHeadIncomingRed,decide_eq_true_eq] using hnot
  have hp : RootPortRed p.1 := (ComponentAdmissible.candidate_RootPortRed (crop T) _).mpr hred
  have hsame : blobProjection (.inl (packAngleTree T)) (rootVertex _)=
      blobProjection (.inl (packAngleTree T)) (headVertex T) :=
    root_head_same_blob_of_red T (allPositive_positiveHead T hT) hred
  have hRange (v : Vertex (.inl (packAngleTree T))) :
      blobProjection _ v=blobProjection _ (rootVertex _) ↔ ∃ j,originalInteriorMap T j=v := by
    rw [hsame]
    change v∈{v | blobProjection _ v=blobProjection _ (headVertex T)} ↔ v∈Set.range (originalInteriorMap T)
    rw [←originalInteriorMap_range T hT]
  have ha : probeAnchor w i true=rootVertex _ := by
    unfold probeAnchor
    exact ite_eq_left rfl
  have hb : actualAnchor w true=rootVertex _ := by
    unfold actualAnchor
    exact ite_eq_left rfl
  obtain ⟨e,he⟩ := probe_whole_component_data w i hc true
  let A : BlobVertices (.inl (packAngleTree T)) (blobProjection _ (rootVertex _)) ≃
      BlobVertices (.inl (probeFinite w i)) (blobProjection _ (probeAnchor w i true)) :=
    Equiv.subtypeEquivRight (fun v => by rw [ha];rfl)
  let B : BlobVertices (.inr w) (blobProjection _ (actualAnchor w true)) ≃
      BlobVertices (.inr w) (blobProjection _ (rootVertex _)) :=
    Equiv.subtypeEquivRight (fun v => by rw [hb])
  let E := A.trans (e.trans B)
  have hE (v : BlobVertices (.inl (packAngleTree T)) (blobProjection _ (rootVertex _))) :
      (E v).val.val=v.val.val ∧
        vertexAngles (.inl (packAngleTree T)) v.val=vertexAngles (.inr w) (E v).val ∧
        incomingLabel (.inl (packAngleTree T)) v.val=incomingLabel (.inr w) (E v).val :=
    he (A v)
  have hAddr (j : InteriorIndex p.1) :
      (originalInteriorMap T j).val=(finitePatchInterior p j).val :=
    originalVertex_val T _
  have hIn (j : InteriorIndex p.1) :
      blobProjection (.inl (packAngleTree T)) (originalInteriorMap T j)=blobProjection _ (rootVertex _) :=
    (hRange _).mpr ⟨j,rfl⟩
  refine ⟨hp,?_,?_⟩
  · intro v
    constructor
    · intro hv
      let z := E.symm ⟨v,hv⟩
      obtain ⟨j,hj⟩ := (hRange z.val).mp z.property
      refine ⟨j,?_⟩
      have ha : v.val=z.val.val := by simpa only [z,Equiv.apply_symm_apply] using (hE z).1
      exact ha.trans ((congrArg Subtype.val hj).symm.trans (hAddr j))
    · rintro ⟨j,hj⟩
      let z : BlobVertices (.inl (packAngleTree T)) (blobProjection _ (rootVertex _)) := ⟨originalInteriorMap T j,hIn j⟩
      have heq : v=(E z).val := Subtype.ext (hj.trans ((hE z).1.trans (hAddr j)).symm)
      rw [heq]
      exact (E z).property
  · intro j
    let z : BlobVertices (.inl (packAngleTree T)) (blobProjection _ (rootVertex _)) := ⟨originalInteriorMap T j,hIn j⟩
    refine ⟨(E z).val,(hE z).1.trans (hAddr j),?_,?_⟩
    · exact (hE z).2.1.symm.trans (originalInteriorMap_angles T hT j)
    · exact (hE z).2.2.symm.trans (originalVertex_incomingLabel T _)

end WP.V5.Brownian.BC.RecordRootSupport
