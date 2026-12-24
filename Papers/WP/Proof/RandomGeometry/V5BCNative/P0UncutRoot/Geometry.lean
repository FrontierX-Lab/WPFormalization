import Papers.WP.Proof.RandomGeometry.V5BCNative.RootLeaf.RootEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.NormalizedRebase
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutPair

/-! OWN root-cut/degree dictionary for the SAME actual P0 root representation.
The incoming root edge is not the first spine edge or the earliest tau. -/
noncomputable section
namespace WP.V5.Brownian.BC.P0UncutRoot
open Common RootLeaf P0RootProposal VertexRoot FirstCut MeasureTheory Set
open WP.V5.Brownian.BC.Geometry

lemma rootRed_associatedCount (p : PatchShape) (hp : RootPortRed p) :
    associatedCount p=blackPorts p := by
  have hr : redBit p=1 := by
    unfold redBit
    rw [hp]
    rfl
  have hd := blackPorts_redBit p
  have hpos := blackPorts_pos p
  rw [hr] at hd
  rw [associatedCount_degree_formula,hr]
  omega

noncomputable def representedInterior (w : Spine 0) (d : RootInfiniteSeed)
    (h : RootCoordinates w d) (i : InteriorIndex d.1) : Vertex (.inr w) :=
  Classical.choose (h i)

lemma representedInterior_address (w : Spine 0) (d : RootInfiniteSeed)
    (h : RootCoordinates w d) (i : InteriorIndex d.1) :
    (representedInterior w d h i).val=(patchInterior d i).val :=
  (Classical.choose_spec (h i)).1

noncomputable def rootInteriorMap (w : Spine 0) (d : RootInfiniteSeed)
    (h : RootRepresents w d) : InteriorIndex d.1 →
      BlobVertices (.inr w) (blobProjection _ (rootVertex _)) := fun i =>
  ⟨representedInterior w d h.2.2.2.1 i,
    (h.2.2.1 _).mpr ⟨i,representedInterior_address w d h.2.2.2.1 i⟩⟩

lemma rootInteriorMap_bijective (w : Spine 0) (d : RootInfiniteSeed) (h : RootRepresents w d) :
    Function.Bijective (rootInteriorMap w d h) := by
  constructor
  · intro i j he
    apply (interiorGeometricVertex d.1 d.2.1).injective
    apply Subtype.ext
    exact (representedInterior_address w d h.2.2.2.1 i).symm.trans
      ((congrArg (fun v => v.val.val) he).trans (representedInterior_address w d h.2.2.2.1 j))
  · intro v
    obtain ⟨i,hi⟩ := (h.2.2.1 v.val).mp v.property
    refine ⟨i,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (representedInterior_address w d h.2.2.2.1 i).trans hi.symm

/-- Whole source root component count, from its exact original-address range.
No unrelated finite counting model is substituted for actual vertices. -/
theorem represented_root_count (w : Spine 0) (d : RootInfiniteSeed) (h : RootRepresents w d) :
    associatedVertexCount (.inr w) (blobProjection _ (rootVertex _))=blackPorts d.1 := by
  change Nat.card (BlobVertices (.inr w) (blobProjection _ (rootVertex _)))= _
  rw [←Nat.card_congr (Equiv.ofBijective _ (rootInteriorMap_bijective w d h))]
  exact rootRed_associatedCount d.1 h.1

def incomingCut (w : Spine 0) : Prop :=
  CutPair (.inr w) (rootVertex _) 0 (codeHead _) 0

def uncutRoot : Set (Spine 0) := {w | ¬incomingCut w}

lemma incomingCut_numeric (w : Spine 0) : incomingCut w ↔
    Real.pi/2≤finiteType (w.val 0)+continuationType (w.val 0) := by
  constructor
  · intro h
    exact (spine_incoming_nonobtuse w 0).mp h.2.2
  · intro h
    refine ⟨Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩,?_,?_⟩
    · trivial
    · exact (spine_incoming_nonobtuse w 0).mpr h

lemma measurableSet_uncutRoot : MeasurableSet uncutRoot := by
  have he : uncutRoot={w : Spine 0 | ¬(Real.pi/2≤finiteType (w.val 0)+continuationType (w.val 0))} := by
    ext w
    exact not_congr (incomingCut_numeric w)
  rw [he]
  have hm : Measurable (fun w : Spine 0 => w.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  exact (measurableSet_le measurable_const
    ((measurable_snd.fst.fst.comp hm).add (measurable_snd.fst.snd.comp hm))).compl

/-- A cut at the original incoming RED root is exactly the trivial K1 root
component. Every nontrivial K>=2 root belongs to the complementary uncut case. -/
theorem incomingCut_iff_degree_one (w : Spine 0) (d : RootInfiniteSeed)
    (h : RootRepresents w d) : incomingCut w ↔ blackPorts d.1=1 := by
  constructor
  · intro hc
    exact (represented_root_count w d h).symm.trans (root_blob_vertex_count (.inr w) hc)
  · intro hk
    by_contra hn
    have hp : Paired (.inr w) (rootVertex _) 0 (codeHead _) 0 :=
      Or.inl ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    have hrel : NoncutNeighbours (.inr w) (rootVertex _) (codeHead _) :=
      ⟨0,0,hp,fun hh => hn ⟨hp,hh⟩⟩
    have he : blobProjection (.inr w) (codeHead _)=blobProjection _ (rootVertex _) :=
      ((blobProjection_eq_iff _ _ _).mpr (Relation.EqvGen.rel _ _ hrel)).symm
    have hc : Nat.card (BlobVertices (.inr w) (blobProjection _ (rootVertex _)))=1 :=
      (represented_root_count w d h).trans hk
    let : Subsingleton (BlobVertices (.inr w) (blobProjection _ (rootVertex _))) :=
      (Nat.card_eq_one_iff_unique.mp hc).1
    have hb := Subsingleton.elim
      (⟨rootVertex _,rfl⟩ : BlobVertices (.inr w) (blobProjection _ (rootVertex _))) ⟨codeHead _,he⟩
    have bad := congrArg (fun v => v.val.val) hb
    cases bad

end WP.V5.Brownian.BC.P0UncutRoot
