import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.CubicInduction
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.PatchCutDefinitions
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The actual red-incoming blob cell forces EVERY cubic incoming angle
to be obtuse. This recovers BC's strict half-angle domain on the SAME stored
coordinates by actual adjacency and actual CutPair clauses. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def redIncomingPatch (s : Shape) : PatchShape := ⟨s,some (Sum.inl ())⟩

theorem redIncoming_interior_root (s : Shape) : IsInterior (redIncomingPatch s) (Sum.inl ()) :=
  ⟨Sum.inr (),rfl⟩

theorem redIncoming_rules_obtuse (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (hr : PatchCutRules (redIncomingPatch s) x) :
    ∀ i : CubicIndex s, ¬headNonobtuse (cubicAngles s x i) 0 := by
  apply cubicDirected_induction s
  · intro i hi
    have hp : Paired (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ (Sum.inl ())) 0
        (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inl i))) 0 := by
      apply (actual_Paired_indexed ⟨s,x⟩ _ 0 _ 0).mpr
      rw [vertexPartition_cubic]
      exact (indexedPaired_incoming s () _ 0 0).mpr
        ⟨rfl,rfl,(nodeAddress_eq_nil_iff s _).mp hi⟩
    have hn := (hr _ _ 0 0 hp).1
      ⟨redIncoming_interior_root s,isInterior_cubic (redIncomingPatch s) i⟩
    have hroot : NonobtuseHalf (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ (Sum.inl ())) 0 := by
      trivial
    intro hc
    apply hn
    exact ⟨hp,hroot,(actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic ⟨s,x⟩ i) 0).mpr hc⟩
  · intro i z j he hi
    have hp : Paired (.inl ⟨s,x⟩)
        (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inl i))) j
        (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inl z))) 0 := by
      apply (actual_Paired_indexed ⟨s,x⟩ _ j _ 0).mpr
      rw [vertexPartition_cubic,vertexPartition_cubic,indexedPaired_nodes]
      exact Or.inl he
    have hn := (hr _ _ j 0 hp).1
      ⟨isInterior_cubic (redIncomingPatch s) i,isInterior_cubic (redIncomingPatch s) z⟩
    have ho := incoming_obtuse_outgoing_nonobtuse _ (strict_cubicAngles_positive s 0 x hx i) hi
    have hj : j=1 ∨ j=2 := by
      rcases he with ⟨_,b,_,hj⟩
      cases b
      · exact Or.inl hj
      · exact Or.inr hj
    have ho' : headNonobtuse (cubicAngles s x i) j := by
      rcases hj with rfl | rfl
      · exact ho.1
      · exact ho.2
    intro hz
    apply hn
    exact ⟨hp,(actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic ⟨s,x⟩ i) j).mpr ho',
      (actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic ⟨s,x⟩ z) 0).mpr hz⟩

theorem redIncoming_rules_half (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (hr : PatchCutRules (redIncomingPatch s) x) (i : CubicIndex s) :
    (cubicAngles s x i).1+(cubicAngles s x i).2<Real.pi/2 :=
  (headNotNonobtuse_incoming_iff _ (strict_cubicAngles_positive s 0 x hx i)).mp
    (redIncoming_rules_obtuse s x hx hr i)

theorem redIncoming_blobCell_half (s : Shape) (x : Coordinates s)
    (hx : BlobPatchCell (redIncomingPatch s) x) (i : CubicIndex s) :
    (cubicAngles s x i).1+(cubicAngles s x i).2<Real.pi/2 := by
  have hfree : StrictAdmissible 0 s x := by
    simpa [patchIncomingType,RootPortRed,redIncomingPatch] using hx.1
  exact redIncoming_rules_half s x hfree hx.2.2 i

end WP.V5.Brownian.BC.CyclicReroot
