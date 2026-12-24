import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.RootRepresents
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.GraftedComplex

/-! The actual GraftVertex carrier: patch REAL vertices plus ALL actual
child vertices, with each artificial incoming child root removed. This is
proved from the OLD RootRepresents, not a new decoder/source result field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestAddresses
open Common VertexRoot P0RootProposal
open WP.V5.Brownian.BC.Geometry

def rootStarSeed (d : RootInfiniteSeed) (m : PatchRootMark d.1) : InfiniteStarSeed :=
  ⟨d.1,((d.2.1,m),d.2.2)⟩

def rootGraftedData (d : RootInfiniteSeed) (m : PatchRootMark d.1) : GraftedData :=
  infiniteGraftedData (rootStarSeed d m)

lemma actual_root_graft_child (d : RootInfiniteSeed) (m : PatchRootMark d.1) (j : BlackPort d.1) :
    (rootGraftedData d m).children j=rootChildrenCode d j := rfl

def actualChildAddressEquiv (c : Code) : {p : List Bool // ValidAddress c p} ≃ RealChildVertex c where
  toFun := fun p => ⟨addressVertex c p.val p.property,by intro h;cases h⟩
  invFun := fun v => ⟨v.val.val.getD [],by
    obtain ⟨⟨p,hp⟩,hn⟩ := v
    cases p with
    | none => exact False.elim (hn rfl)
    | some p => exact hp⟩
  left_inv := by intro p;rfl
  right_inv := by
    intro v
    obtain ⟨⟨p,hp⟩,hn⟩ := v
    cases p with
    | none => exact False.elim (hn rfl)
    | some p => rfl

def rootGraftCarrierEquiv (d : RootInfiniteSeed) (m : PatchRootMark d.1) :
    RootAddressCarrier d ≃ GraftVertex (rootGraftedData d m) := by
  change (InteriorIndex d.1 ⊕ (Σ j : BlackPort d.1,{p : List Bool // ValidAddress (rootChildrenCode d j) p})) ≃
    (InteriorIndex d.1 ⊕ (Σ j : BlackPort d.1,RealChildVertex (rootChildrenCode d j)))
  exact Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight (fun j => actualChildAddressEquiv (rootChildrenCode d j)))

def rootSourceAddress (d : RootInfiniteSeed) : RootAddressCarrier d → Option (List Bool) :=
  Sum.elim (fun i => (patchInterior d i).val) (fun q => some (rootPortPath d q.1++q.2.val))

/-- ALL original source vertices, ALL real patch/child vertices, and the
literal inverse address formula. An arbitrary mark changes no child/tree. -/
theorem actual_rootRepresents_graft_vertices (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) :
    ∃ e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m),
      ∀ z : RootAddressCarrier d,
        (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z := by
  obtain ⟨E,hI,hC⟩ := actual_rootRepresents_carrier w d hd
  let G := rootGraftCarrierEquiv d m
  refine ⟨E.symm.trans G,?_⟩
  intro z
  have he : (E.symm.trans G).symm (G z)=E z := by simp
  change ((E.symm.trans G).symm (G z)).val=_
  rw [he]
  cases z with
  | inl i => exact hI i
  | inr q => exact hC q.1 q.2

end WP.V5.Brownian.BC.RootForestAddresses
