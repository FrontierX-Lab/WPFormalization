import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.Location

/-! Literal unique full address partition, including the nil shape. No
validity/source law or future-tree independence is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestAddresses
open Common VertexRoot

lemma actual_location_address_bijective (s : Shape) : Function.Bijective (locationAddress s) := by
  induction s with
  | nil =>
    constructor
    · intro x y h
      rcases x with x | ⟨x,p⟩
      · exact Empty.elim x
      rcases y with y | ⟨y,q⟩
      · exact Empty.elim y
      have hp : p=q := h
      cases x
      cases y
      exact hp ▸ rfl
    · intro p
      exact ⟨Sum.inr ((),p),rfl⟩
  | node u l r hl hr =>
    cases u
    let L : Location l ≃ List Bool := Equiv.ofBijective _ hl
    let R : Location r ≃ List Bool := Equiv.ofBijective _ hr
    let E : Location (.node () l r) ≃ List Bool :=
      ((nodeLocationEquiv l r).trans
        (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr L R))).trans listHeadEquiv
    have he : locationAddress (.node () l r)=E := by
      funext z
      exact actual_node_location_address l r z
    rw [he]
    exact E.bijective

def actualLocationEquiv (s : Shape) : Location s ≃ List Bool :=
  Equiv.ofBijective (locationAddress s) (actual_location_address_bijective s)

lemma actual_location_partition (s : Shape) (p : List Bool) :
    ∃! z : Location s,locationAddress s z=p :=
  (actual_location_address_bijective s).existsUnique p

end WP.V5.Brownian.BC.RootForestAddresses
