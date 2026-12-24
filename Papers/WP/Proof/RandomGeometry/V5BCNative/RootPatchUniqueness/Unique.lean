import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPatchUniqueness.Interior

/-! The published support relation cannot choose a different finite root
patch. Whole actual component addresses/angles determine its entire seed. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPatchUniqueness
open Common VertexRoot CyclicReroot P0RootProposal
open WP.V5.Brownian.BC.Geometry

theorem root_observation_transfer (w : Spine 0) (d e : RootBlobSeed)
    (hd : ActualRootPatch w d) (he : ActualRootPatch w e) (a : List Bool) (ab : ℝ×ℝ)
    (hobs : cubicObservation (decode d.1.shape d.2) a=some ab) :
    cubicObservation (decode e.1.shape e.2) a=some ab := by
  obtain ⟨i,hi,hA⟩ := (cubicObservation_decode_iff d.1.shape d.2 a ab).mp hobs
  obtain ⟨v,hva,hvb,hvA⟩ := represented_cubic w d hd i
  obtain ⟨j,hj⟩ := (he.2.1 v).mp hvb
  cases j with
  | inr j =>
    have hnone := hj.trans (patchInterior_red_address e he.1 j)
    rw [hva] at hnone
    cases hnone
  | inl j =>
    obtain ⟨u,hu,huA,_⟩ := he.2.2 (Sum.inl j)
    have huv : u=v := Subtype.ext (hu.trans hj.symm)
    have haddr := (patchInterior_cubic_address e j).symm.trans (hj.symm.trans hva)
    have hsame : nodeAddress e.1.shape (embedCubicNode e.1.shape j)=a :=
      (Option.some.inj haddr).trans hi
    have hang : cubicAngles e.1.shape e.2 j=ab := by
      apply Option.some.inj
      calc
        some (cubicAngles e.1.shape e.2 j)=vertexAngles (.inr w) u :=
          (huA.trans (patchInterior_cubic_angles e j)).symm
        _=vertexAngles (.inr w) v := congrArg (vertexAngles (.inr w)) huv
        _=some ab := hvA.trans (congrArg some hA)
    exact (cubicObservation_decode_iff e.1.shape e.2 a ab).mpr ⟨j,hsame,hang⟩

/-- SAME finite shape AND all original continuous angle coordinates. No
unlabelled-shape, count or isomorphism substitute is used. -/
theorem actualRootPatch_finiteTree_unique (w : Spine 0) (d e : RootBlobSeed)
    (hd : ActualRootPatch w d) (he : ActualRootPatch w e) :
    (⟨d.1.shape,d.2⟩ : FiniteTree)=⟨e.1.shape,e.2⟩ := by
  apply finiteTree_of_cubicObservations
  intro a
  cases ho : cubicObservation (decode d.1.shape d.2) a with
  | none =>
    cases hu : cubicObservation (decode e.1.shape e.2) a with
    | none => rfl
    | some ab =>
      have hbad := root_observation_transfer w e d he hd a ab hu
      rw [ho] at hbad
      cases hbad
  | some ab => exact (root_observation_transfer w d e hd he a ab ho).symm

def redRootSeed (t : FiniteTree) : RootBlobSeed :=
  ⟨⟨t.1,some (Sum.inl ())⟩,t.2⟩

theorem actualRootPatch_eq_red (w : Spine 0) (d : RootBlobSeed) (hd : ActualRootPatch w d) :
    d=redRootSeed ⟨d.1.shape,d.2⟩ := by
  rcases d with ⟨⟨s,red⟩,x⟩
  have hr := hd.1
  change red=some (Sum.inl ()) at hr
  cases hr
  rfl

/-- Full finite root seed uniqueness, without any child-law premise. -/
theorem actualRootPatch_unique (w : Spine 0) (d e : RootBlobSeed)
    (hd : ActualRootPatch w d) (he : ActualRootPatch w e) : d=e := by
  calc
    d=redRootSeed ⟨d.1.shape,d.2⟩ := actualRootPatch_eq_red w d hd
    _=redRootSeed ⟨e.1.shape,e.2⟩ := congrArg redRootSeed (actualRootPatch_finiteTree_unique w d e hd he)
    _=e := (actualRootPatch_eq_red w e he).symm

/-- The native P0 prior support cannot select another angular root seed.
Its whole-child fields are not needed or assumed by the uniqueness proof. -/
theorem represented_rootBlobSeed_unique (w : Spine 0) (d e : RootInfiniteSeed)
    (hd : RootRepresents w d) (he : RootRepresents w e) : rootBlobSeed d=rootBlobSeed e :=
  actualRootPatch_unique w _ _ (rootRepresents_actualRootPatch w d hd)
    (rootRepresents_actualRootPatch w e he)

end WP.V5.Brownian.BC.RootPatchUniqueness
