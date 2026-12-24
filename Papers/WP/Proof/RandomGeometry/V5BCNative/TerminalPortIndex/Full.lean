import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortIndex.Downward

/-! Transport ALL original black ports, including the separate incoming nil
child. Only the marked surviving downward port changes its full descendant.
The red bounds are the existing exact bijection's ordinary domain conditions. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalPortIndex
open Common WP.V5.Brownian.BC.Geometry VertexRoot ComponentPruning ComponentPatch
open TerminalStability TerminalPort HeadForest

theorem fill_candidateSeed_stable (b : BlackContext) (red : Bool) (u v : AngleTree) :
    candidateSeed (b.fill u) red=candidateSeed (b.fill v) red := by
  calc
    _=candidateSeed (eraseBlack (b.fill u)) red := (candidateSeed_eraseBlack _ red).symm
    _=candidateSeed (eraseBlack (b.fill v)) red :=
      congrArg (fun c => candidateSeed c red) (eraseBlack_fill b u v)
    _=_ := candidateSeed_eraseBlack _ red

theorem fill_retainedRedLeaves (b : BlackContext) (u v : AngleTree) :
    retainedRedLeaves (b.fill u)=retainedRedLeaves (b.fill v) := by
  have h := congrArg retainedRedLeaves (eraseBlack_fill b u v)
  simpa only [retainedRedLeaves_eraseBlack] using h

def fullAddress (c : CroppedTree) (red : Bool) : IncomingBlack red⊕BlackIndex c → Option (List Bool) :=
  Sum.elim (fun _ => none) (fun j => some (blackAddress c j))

def portAddress (c : CroppedTree) (red : Bool) (j : BlackPort (candidatePatch c red)) : Option (List Bool) :=
  vertexAddress (candidatePatch c red).shape (embedLeaf (candidatePatch c red).shape j.val)

theorem portAddress_fullBlackPort (c : CroppedTree) (red : Bool) (j : IncomingBlack red⊕BlackIndex c) :
    portAddress c red (fullBlackPort c red j)=fullAddress c red j := by
  cases j with
  | inl j => rfl
  | inr j => exact congrArg some (blackLeafNode_address c j)

def fullIndexEquiv (b : BlackContext) (red : Bool) (u v : AngleTree) :
    IncomingBlack red⊕BlackIndex (b.fill u) ≃ IncomingBlack red⊕BlackIndex (b.fill v) :=
  Equiv.sumCongr (Equiv.refl _) (indexEquiv b u v)

theorem fullIndexEquiv_address (b : BlackContext) (red : Bool) (u v : AngleTree)
    (j : IncomingBlack red⊕BlackIndex (b.fill u)) :
    fullAddress (b.fill v) red (fullIndexEquiv b red u v j)=fullAddress (b.fill u) red j := by
  cases j with
  | inl j => rfl
  | inr j => exact congrArg some (indexEquiv_address b u v j)

theorem fullIndexEquiv_descendant_other (b : BlackContext) (red : Bool) (u v : AngleTree)
    (j : IncomingBlack red⊕BlackIndex (b.fill u)) (hj : j≠Sum.inr (slotIndex b u)) :
    fullBlackDescendant (b.fill v) red (fullIndexEquiv b red u v j)=fullBlackDescendant (b.fill u) red j := by
  cases j with
  | inl j => rfl
  | inr j => exact indexEquiv_descendant_other b u v j (fun h => hj (congrArg Sum.inr h))

def survivorPort (b : BlackContext) (red : Bool) (u : AngleTree) :
    BlackPort (candidatePatch (b.fill u) red) :=
  fullBlackPort (b.fill u) red (Sum.inr (slotIndex b u))

def portPayload (c : CroppedTree) (red : Bool) (hc : retainedRedLeaves c≤1)
    (hin : red=true → retainedRedLeaves c=0) (j : BlackPort (candidatePatch c red)) : AngleTree :=
  fullBlackDescendant c red ((fullBlackPortEquiv c red hc hin).symm j)

def portTransport (b : BlackContext) (red : Bool) (u v : AngleTree)
    (hu : retainedRedLeaves (b.fill u)≤1) (hv : retainedRedLeaves (b.fill v)≤1)
    (hiu : red=true → retainedRedLeaves (b.fill u)=0)
    (hiv : red=true → retainedRedLeaves (b.fill v)=0) :
    BlackPort (candidatePatch (b.fill u) red) ≃ BlackPort (candidatePatch (b.fill v) red) :=
  ((fullBlackPortEquiv (b.fill u) red hu hiu).symm.trans (fullIndexEquiv b red u v)).trans
    (fullBlackPortEquiv (b.fill v) red hv hiv)

theorem portTransport_survivor (b : BlackContext) (red : Bool) (u v : AngleTree)
    (hu : retainedRedLeaves (b.fill u)≤1) (hv : retainedRedLeaves (b.fill v)≤1)
    (hiu : red=true → retainedRedLeaves (b.fill u)=0)
    (hiv : red=true → retainedRedLeaves (b.fill v)=0) :
    portTransport b red u v hu hv hiu hiv (survivorPort b red u)=survivorPort b red v := by
  change (fullBlackPortEquiv (b.fill v) red hv hiv)
    (fullIndexEquiv b red u v ((fullBlackPortEquiv (b.fill u) red hu hiu).symm
      ((fullBlackPortEquiv (b.fill u) red hu hiu) (Sum.inr (slotIndex b u)))))=_
  rw [Equiv.symm_apply_apply]
  exact congrArg (fullBlackPort (b.fill v) red ∘ Sum.inr) (indexEquiv_slot b u v)

theorem portPayload_survivor (b : BlackContext) (red : Bool) (u : AngleTree)
    (hu : retainedRedLeaves (b.fill u)≤1) (hiu : red=true → retainedRedLeaves (b.fill u)=0) :
    portPayload (b.fill u) red hu hiu (survivorPort b red u)=u := by
  change fullBlackDescendant (b.fill u) red ((fullBlackPortEquiv (b.fill u) red hu hiu).symm
    ((fullBlackPortEquiv (b.fill u) red hu hiu) (Sum.inr (slotIndex b u))))=_
  rw [Equiv.symm_apply_apply]
  exact slotIndex_descendant b u

/-- The original incoming black port is the forced nil child, not an
independent ordinary child and not a duplicated incoming red root. -/
theorem portPayload_incoming_nil (c : CroppedTree) (red : Bool)
    (hc : retainedRedLeaves c≤1) (hin : red=true → retainedRedLeaves c=0)
    (j : IncomingBlack red) :
    portPayload c red hc hin (fullBlackPort c red (Sum.inl j))=.nil := by
  change fullBlackDescendant c red ((fullBlackPortEquiv c red hc hin).symm
    ((fullBlackPortEquiv c red hc hin) (Sum.inl j)))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem portTransport_incoming (b : BlackContext) (red : Bool) (u v : AngleTree)
    (hu : retainedRedLeaves (b.fill u)≤1) (hv : retainedRedLeaves (b.fill v)≤1)
    (hiu : red=true → retainedRedLeaves (b.fill u)=0)
    (hiv : red=true → retainedRedLeaves (b.fill v)=0) (j : IncomingBlack red) :
    portTransport b red u v hu hv hiu hiv (fullBlackPort (b.fill u) red (Sum.inl j))=
      fullBlackPort (b.fill v) red (Sum.inl j) := by
  change (fullBlackPortEquiv (b.fill v) red hv hiv)
    (fullIndexEquiv b red u v ((fullBlackPortEquiv (b.fill u) red hu hiu).symm
      ((fullBlackPortEquiv (b.fill u) red hu hiu) (Sum.inl j))))=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem portTransport_address (b : BlackContext) (red : Bool) (u v : AngleTree)
    (hu : retainedRedLeaves (b.fill u)≤1) (hv : retainedRedLeaves (b.fill v)≤1)
    (hiu : red=true → retainedRedLeaves (b.fill u)=0)
    (hiv : red=true → retainedRedLeaves (b.fill v)=0)
    (j : BlackPort (candidatePatch (b.fill u) red)) :
    portAddress (b.fill v) red (portTransport b red u v hu hv hiu hiv j)=portAddress (b.fill u) red j := by
  let E := fullBlackPortEquiv (b.fill u) red hu hiu
  change portAddress (b.fill v) red
    (fullBlackPort (b.fill v) red (fullIndexEquiv b red u v (E.symm j)))=_
  rw [portAddress_fullBlackPort,fullIndexEquiv_address]
  exact (portAddress_fullBlackPort (b.fill u) red (E.symm j)).symm.trans
    (congrArg (portAddress (b.fill u) red) (E.apply_symm_apply j))

theorem portPayload_transport_other (b : BlackContext) (red : Bool) (u v : AngleTree)
    (hu : retainedRedLeaves (b.fill u)≤1) (hv : retainedRedLeaves (b.fill v)≤1)
    (hiu : red=true → retainedRedLeaves (b.fill u)=0)
    (hiv : red=true → retainedRedLeaves (b.fill v)=0)
    (j : BlackPort (candidatePatch (b.fill u) red)) (hj : j≠survivorPort b red u) :
    portPayload (b.fill v) red hv hiv (portTransport b red u v hu hv hiu hiv j)=
      portPayload (b.fill u) red hu hiu j := by
  let E := fullBlackPortEquiv (b.fill u) red hu hiu
  change fullBlackDescendant (b.fill v) red
    ((fullBlackPortEquiv (b.fill v) red hv hiv).symm
      ((fullBlackPortEquiv (b.fill v) red hv hiv) (fullIndexEquiv b red u v (E.symm j))))=_
  rw [Equiv.symm_apply_apply]
  apply fullIndexEquiv_descendant_other
  intro he
  apply hj
  exact (E.apply_symm_apply j).symm.trans (congrArg E he)

end WP.V5.Brownian.BC.TerminalPortIndex
