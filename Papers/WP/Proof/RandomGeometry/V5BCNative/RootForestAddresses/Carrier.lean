import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.PatchRoot

/-! Restrict the proved literal address bijection to ACTUAL valid vertices.
The hypotheses are only the original interior addresses and ALL child-cone
validity (supplied by the existing full child observation dictionary), not a
new forest law/geometry/desired-convergence field. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestAddresses
open Common VertexRoot
open WP.V5.Brownian.BC.Geometry

def sourceValid (c : Code) : Option (List Bool) → Prop
  | none => True
  | some p => ValidAddress c p

abbrev ChildAddressCarrier (s : Shape) (children : BlackPort (incomingRedPatch s) → Code) :=
  InteriorIndex (incomingRedPatch s) ⊕
    (Σ j : BlackPort (incomingRedPatch s), {p : List Bool // ValidAddress (children j) p})

def locationValid (s : Shape) (children : BlackPort (incomingRedPatch s) → Code) :
    RootLocation s → Prop :=
  Sum.elim (fun _ => True) (fun q => ValidAddress (children q.1) q.2)

def validLocationEquiv (s : Shape) (children : BlackPort (incomingRedPatch s) → Code) :
    {z : RootLocation s // locationValid s children z} ≃ ChildAddressCarrier s children where
  toFun := fun z => match z with
    | ⟨Sum.inl i,_⟩ => Sum.inl i
    | ⟨Sum.inr (j,p),h⟩ => Sum.inr ⟨j,⟨p,h⟩⟩
  invFun := Sum.elim (fun i => ⟨Sum.inl i,trivial⟩)
    (fun q => ⟨Sum.inr (q.1,q.2.val),q.2.property⟩)
  left_inv := by
    intro z
    obtain ⟨z,h⟩ := z
    cases z with
    | inl i => rfl
    | inr q => rcases q with ⟨j,p⟩;rfl
  right_inv := by
    intro z
    cases z with
    | inl i => rfl
    | inr q => rcases q with ⟨j,p,h⟩;rfl

lemma actual_location_valid (c : Code) (s : Shape)
    (children : BlackPort (incomingRedPatch s) → Code)
    (hInterior : ∀ i : InteriorIndex (incomingRedPatch s),
      sourceValid c (actualRootAddressEquiv s (Sum.inl i)))
    (hChild : ∀ (j : BlackPort (incomingRedPatch s)) (p : List Bool),
      ValidAddress c (blackPortAddress s j++p) ↔ ValidAddress (children j) p)
    (z : RootLocation s) :
    locationValid s children z ↔ sourceValid c (actualRootAddressEquiv s z) := by
  cases z with
  | inl i => exact ⟨fun _ => hInterior i,fun _ => trivial⟩
  | inr q =>
    obtain ⟨j,p⟩ := q
    rw [actual_port_cone_address]
    exact (hChild j p).symm

def actualCarrierEquiv (c : Code) (s : Shape)
    (children : BlackPort (incomingRedPatch s) → Code)
    (hInterior : ∀ i : InteriorIndex (incomingRedPatch s),
      sourceValid c (actualRootAddressEquiv s (Sum.inl i)))
    (hChild : ∀ (j : BlackPort (incomingRedPatch s)) (p : List Bool),
      ValidAddress c (blackPortAddress s j++p) ↔ ValidAddress (children j) p) :
    ChildAddressCarrier s children ≃ Vertex c :=
  (validLocationEquiv s children).symm.trans
    (Equiv.subtypeEquiv (actualRootAddressEquiv s)
      (actual_location_valid c s children hInterior hChild))

lemma actual_carrier_interior (c : Code) (s : Shape)
    (children : BlackPort (incomingRedPatch s) → Code)
    (hInterior : ∀ i : InteriorIndex (incomingRedPatch s),
      sourceValid c (actualRootAddressEquiv s (Sum.inl i)))
    (hChild : ∀ (j : BlackPort (incomingRedPatch s)) (p : List Bool),
      ValidAddress c (blackPortAddress s j++p) ↔ ValidAddress (children j) p)
    (i : InteriorIndex (incomingRedPatch s)) :
    (actualCarrierEquiv c s children hInterior hChild (Sum.inl i)).val=
      actualRootAddressEquiv s (Sum.inl i) := rfl

lemma actual_carrier_child (c : Code) (s : Shape)
    (children : BlackPort (incomingRedPatch s) → Code)
    (hInterior : ∀ i : InteriorIndex (incomingRedPatch s),
      sourceValid c (actualRootAddressEquiv s (Sum.inl i)))
    (hChild : ∀ (j : BlackPort (incomingRedPatch s)) (p : List Bool),
      ValidAddress c (blackPortAddress s j++p) ↔ ValidAddress (children j) p)
    (j : BlackPort (incomingRedPatch s)) (p : {p : List Bool // ValidAddress (children j) p}) :
    (actualCarrierEquiv c s children hInterior hChild (Sum.inr ⟨j,p⟩)).val=
      some (blackPortAddress s j++p.val) := rfl

end WP.V5.Brownian.BC.RootForestAddresses
