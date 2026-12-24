import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.Carrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0RootProposal.Representation
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootChildObservation.Lambdas

/-! Actual old RootRepresents instantiation: ALL original vertices occur
once as a real root interior or a complete actual black child descendant.
No requested forest law, isometry or convergence is inserted as a field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestAddresses
open Common VertexRoot P0RootProposal RootChildObservation
open WP.V5.Brownian.BC.Geometry

open Classical in
def rootChildrenCode (d : RootInfiniteSeed) (j : BlackPort d.1) : Code :=
  if h : j=d.2.2.1 then infiniteChildCode d.2.2.2.2
  else finiteChildCode (d.2.2.2.1 ⟨j,h⟩)

def rootPortPath (d : RootInfiniteSeed) (j : BlackPort d.1) : List Bool :=
  (patchStub d j).val.getD []

lemma actual_rootPortPath_some (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (j : BlackPort d.1) :
    (patchStub d j).val=some (rootPortPath d j) := by
  obtain ⟨a,L,ha,_,_⟩ := hd.2.2.2.2.2 j
  simp only [rootPortPath,ha,Option.getD_some]

abbrev RootAddressCarrier (d : RootInfiniteSeed) :=
  InteriorIndex d.1 ⊕ (Σ j : BlackPort d.1,{p : List Bool // ValidAddress (rootChildrenCode d j) p})

theorem actual_rootRepresents_carrier (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) :
    ∃ e : RootAddressCarrier d ≃ Vertex (.inr w),
      (∀ i : InteriorIndex d.1,(e (Sum.inl i)).val=(patchInterior d i).val) ∧
      ∀ (j : BlackPort d.1) (p : {p : List Bool // ValidAddress (rootChildrenCode d j) p}),
        (e (Sum.inr ⟨j,p⟩)).val=some (rootPortPath d j++p.val) := by
  rcases d with ⟨⟨s,red⟩,x,I,f,v⟩
  have hred : red=some (Sum.inl ()) := hd.1
  subst red
  let D : RootInfiniteSeed := ⟨incomingRedPatch s,(x,⟨I,(f,v)⟩)⟩
  change RootRepresents w D at hd
  change ∃ e : RootAddressCarrier D ≃ Vertex (.inr w),
    (∀ i : InteriorIndex D.1,(e (Sum.inl i)).val=(patchInterior D i).val) ∧
    ∀ (j : BlackPort D.1) (p : {p : List Bool // ValidAddress (rootChildrenCode D j) p}),
      (e (Sum.inr ⟨j,p⟩)).val=some (rootPortPath D j++p.val)
  have hi (i : InteriorIndex (incomingRedPatch s)) :
      sourceValid (.inr w) (actualRootAddressEquiv s (Sum.inl i)) := by
    rw [actual_interior_address s x i]
    obtain ⟨u,hu,_,_⟩ := hd.2.2.2.1 i
    change sourceValid (.inr w) (patchInterior D i).val
    rw [←hu]
    exact u.property
  have hpath (j : BlackPort (incomingRedPatch s)) : rootPortPath D j=blackPortAddress s j := by
    change (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inr j.val))).val.getD []=_
    rw [←actual_black_port_address s x j]
    rfl
  have hc (j : BlackPort (incomingRedPatch s)) (p : List Bool) :
      ValidAddress (.inr w) (blackPortAddress s j++p) ↔ ValidAddress (rootChildrenCode D j) p := by
    obtain ⟨a,L,ha,_,hs⟩ := hd.2.2.2.2.2 j
    have hab : a=blackPortAddress s j :=
      (Option.some.inj ((actual_black_port_address s x j).trans ha)).symm
    subst a
    by_cases hj : j=D.2.2.1
    · simp only [dite_eq_left hj] at hs
      obtain ⟨m,hm,ht⟩ := hs
      have h := actual_infinite_child_valid w (halfSpineGeometry D.2.2.2.2)
        (blackPortAddress s j) m L hm (fun n => (ht n).symm) p
      simpa only [rootChildrenCode,dite_eq_left hj,infiniteChildCode] using h
    · simp only [dite_eq_right hj] at hs
      obtain ⟨t,ht,hpack⟩ := hs
      have h := actual_finite_child_valid (.inr w) (blackPortAddress s j) t L ht p
      rw [hpack] at h
      simpa only [rootChildrenCode,dite_eq_right hj,finiteChildCode] using h
  refine ⟨actualCarrierEquiv (.inr w) s (rootChildrenCode D) hi hc,?_,?_⟩
  · intro i
    exact (actual_carrier_interior (.inr w) s (rootChildrenCode D) hi hc i).trans
      (actual_interior_address s x i)
  · intro j p
    rw [actual_carrier_child,hpath]

end WP.V5.Brownian.BC.RootForestAddresses
