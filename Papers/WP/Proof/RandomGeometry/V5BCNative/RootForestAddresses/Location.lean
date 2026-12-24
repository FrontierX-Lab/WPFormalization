import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobVertexPartition

/-! The SAME existing shape/node/leaf addresses. Every finite binary prefix
is split into a real cubic or a complete leaf cone, not an arbitrary code. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestAddresses
open Common VertexRoot

abbrev Location (s : Shape) := CubicIndex s ⊕ (LeafNodeIndex s × List Bool)

def locationAddress (s : Shape) : Location s → List Bool :=
  Sum.elim (fun i => nodeAddress s (embedCubicNode s i))
    (fun q => nodeAddress s (embedLeafNode s q.1)++q.2)

def nodeLocationEquiv (l r : Shape) :
    Location (.node () l r) ≃ Unit ⊕ (Location l ⊕ Location r) where
  toFun := Sum.elim
    (Sum.elim Sum.inl (Sum.elim (fun i => Sum.inr (Sum.inl (Sum.inl i)))
      (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    (fun q => match q.1 with
      | Sum.inl i => Sum.inr (Sum.inl (Sum.inr (i,q.2)))
      | Sum.inr i => Sum.inr (Sum.inr (Sum.inr (i,q.2))))
  invFun := Sum.elim (fun u => Sum.inl (Sum.inl u))
    (Sum.elim
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i)))
        (fun q => Sum.inr (Sum.inl q.1,q.2)))
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inr i)))
        (fun q => Sum.inr (Sum.inr q.1,q.2))))
  left_inv := by
    intro z
    rcases z with (_ | (_ | _)) | ⟨i,p⟩
    all_goals first | rfl | (cases i <;> rfl)
  right_inv := by
    intro z
    rcases z with _ | ((_ | _) | (_ | _)) <;> rfl

def listHeadEquiv : Unit ⊕ (List Bool ⊕ List Bool) ≃ List Bool where
  toFun := Sum.elim (fun _ => []) (Sum.elim (List.cons false) (List.cons true))
  invFun := fun p => match p with
    | [] => Sum.inl ()
    | false::q => Sum.inr (Sum.inl q)
    | true::q => Sum.inr (Sum.inr q)
  left_inv := by intro z; rcases z with _ | (_ | _) <;> rfl
  right_inv := by intro z; cases z with | nil => rfl | cons b p => cases b <;> rfl

lemma actual_node_location_address (l r : Shape) (z : Location (.node () l r)) :
    locationAddress (.node () l r) z=
      listHeadEquiv (Sum.map id (Sum.map (locationAddress l) (locationAddress r))
        ((nodeLocationEquiv l r) z)) := by
  rcases z with (_ | (_ | _)) | ⟨i,p⟩
  all_goals first | rfl | (cases i <;> rfl)

end WP.V5.Brownian.BC.RootForestAddresses
