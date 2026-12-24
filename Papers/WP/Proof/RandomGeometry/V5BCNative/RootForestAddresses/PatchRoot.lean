import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestAddresses.Bijection
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.AnglesAtVertices
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalNonobtuse

/-! Exact actual incoming-red-root patch carrier. The root is interior; ALL
other leaves are actual black ports. Nil and its unique black cone remain. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestAddresses
open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

def incomingRedPatch (s : Shape) : PatchShape := ⟨s,some (Sum.inl ())⟩

def blackNodeEquiv (s : Shape) : BlackPort (incomingRedPatch s) ≃ LeafNodeIndex s where
  toFun := fun j => match hj : j.val with
    | Sum.inl _ => False.elim (j.property (by rw [hj];rfl))
    | Sum.inr i => i
  invFun := fun i => ⟨Sum.inr i,by simp [incomingRedPatch]⟩
  left_inv := by
    intro j
    obtain ⟨j,hj⟩ := j
    cases j with
    | inl u => cases u;exact False.elim (hj rfl)
    | inr i => rfl
  right_inv := by intro i;rfl

abbrev RootLocation (s : Shape) :=
  InteriorIndex (incomingRedPatch s) ⊕ (BlackPort (incomingRedPatch s) × List Bool)

def rootLocationEquiv (s : Shape) : RootLocation s ≃ Unit ⊕ Location s where
  toFun := Sum.elim
    (Sum.elim (fun i => Sum.inr (Sum.inl i)) Sum.inl)
    (fun q => Sum.inr (Sum.inr (blackNodeEquiv s q.1,q.2)))
  invFun := Sum.elim (fun u => Sum.inl (Sum.inr u))
    (Sum.elim (fun i => Sum.inl (Sum.inl i))
      (fun q => Sum.inr ((blackNodeEquiv s).symm q.1,q.2)))
  left_inv := by
    intro z
    rcases z with (_ | _) | ⟨j,p⟩
    · rfl
    · rfl
    · simp
  right_inv := by
    intro z
    rcases z with _ | (_ | ⟨j,p⟩)
    · rfl
    · rfl
    · simp

def optionHeadEquiv : Unit ⊕ List Bool ≃ Option (List Bool) where
  toFun := Sum.elim (fun _ => none) some
  invFun := fun p => match p with | none => Sum.inl () | some q => Sum.inr q
  left_inv := by intro z;rcases z with _ | _ <;> rfl
  right_inv := by intro z;cases z <;> rfl

def actualRootAddressEquiv (s : Shape) : RootLocation s ≃ Option (List Bool) :=
  ((rootLocationEquiv s).trans (Equiv.sumCongr (Equiv.refl Unit) (actualLocationEquiv s))).trans
    optionHeadEquiv

def blackPortAddress (s : Shape) (j : BlackPort (incomingRedPatch s)) : List Bool :=
  nodeAddress s (embedLeafNode s (blackNodeEquiv s j))

lemma actual_interior_address (s : Shape) (x : Coordinates s) (i : InteriorIndex (incomingRedPatch s)) :
    actualRootAddressEquiv s (Sum.inl i)=
      (interiorGeometricVertex (incomingRedPatch s) x i).val := by
  rcases i with i | i
  · change CubicIndex s at i
    change some (nodeAddress s (embedCubicNode s i))=
      (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inl i))).val
    rw [vertexPartition_cubic]
    rfl
  · cases i
    rfl

lemma actual_black_port_address (s : Shape) (x : Coordinates s)
    (j : BlackPort (incomingRedPatch s)) :
    some (blackPortAddress s j)=
      (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inr j.val))).val := by
  obtain ⟨j,hj⟩ := j
  cases j with
  | inl u => cases u;exact False.elim (hj rfl)
  | inr i =>
    change LeafNodeIndex s at i
    change some (nodeAddress s (embedLeafNode s i))=
      (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inr (Sum.inr i)))).val
    rw [vertexPartition_leaf]
    rfl

lemma actual_port_cone_address (s : Shape) (j : BlackPort (incomingRedPatch s)) (p : List Bool) :
    actualRootAddressEquiv s (Sum.inr (j,p))=some (blackPortAddress s j++p) := rfl

/-- Unique original address = actual interior OR one actual black port
followed by an arbitrary full child address. No source law is a hypothesis. -/
theorem actual_root_patch_address_partition (s : Shape) (p : Option (List Bool)) :
    ∃! z : RootLocation s,actualRootAddressEquiv s z=p :=
  (actualRootAddressEquiv s).bijective.existsUnique p

end WP.V5.Brownian.BC.RootForestAddresses
