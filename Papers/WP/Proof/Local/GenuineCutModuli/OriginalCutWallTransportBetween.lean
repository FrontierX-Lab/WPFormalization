import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation

/-! Literal lifted walls over two differently marked actual surfaces are
identified by the exact transported primitive conjugacy words. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (hf : ∀ i, (b i).deck = f (a i).deck)

include ha hb hf in
private theorem original_transported_wall_eq_iff {i j : Fin m} {d e : Deck Γ} :
    orderedLiftedWall Λ b i (f d) = orderedLiftedWall Λ b j (f e) ↔
      orderedLiftedWall Γ a i d = orderedLiftedWall Γ a j e := by
  have hP (k : Fin m) : (f e)⁻¹*(f d) ∈ Subgroup.zpowers (b k).deck ↔
      e⁻¹*d ∈ Subgroup.zpowers (a k).deck := by
    have hMap : (Subgroup.zpowers (a k).deck).map f.toMonoidHom = Subgroup.zpowers (b k).deck := by
      rw [MonoidHom.map_zpowers]
      exact congrArg Subgroup.zpowers (hf k).symm
    rw [← hMap,Subgroup.mem_map_equiv,← map_inv,← map_mul,f.symm_apply_apply]
  constructor
  · intro h
    have hij := orderedLiftedWall_label_eq Λ b hb h
    subst j
    exact (orderedLiftedWall_eq_same_label_iff Γ a i d e).mpr
      ((hP i).mp ((orderedLiftedWall_eq_same_label_iff Λ b i (f d) (f e)).mp h))
  · intro h
    have hij := orderedLiftedWall_label_eq Γ a ha h
    subst j
    exact (orderedLiftedWall_eq_same_label_iff Λ b i (f d) (f e)).mpr
      ((hP i).mpr ((orderedLiftedWall_eq_same_label_iff Γ a i d e).mp h))

private def originalTransportedWallFun (L : LiftedWall Γ a) : LiftedWall Λ b :=
  orderedLiftedWall Λ b L.property.choose (f L.property.choose_spec.choose)

include ha hb hf in
private theorem originalTransportedWallFun_ordered (i : Fin m) (d : Deck Γ) :
    originalTransportedWallFun Γ Λ a b f (orderedLiftedWall Γ a i d) = orderedLiftedWall Λ b i (f d) := by
  let L := orderedLiftedWall Γ a i d
  apply (original_transported_wall_eq_iff Γ Λ a b ha hb f hf).mpr
  exact Subtype.ext L.property.choose_spec.choose_spec.symm

/-- Transport all genuine lifted walls between the two actual ordered
geodesic cut families, over the original marked deck equivalence. -/
def originalTransportedWallEquiv : LiftedWall Γ a ≃ LiftedWall Λ b := by
  let F := originalTransportedWallFun Γ Λ a b f
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro L M h
    have h' := (original_transported_wall_eq_iff Γ Λ a b ha hb f hf).mp h
    exact (Subtype.ext L.property.choose_spec.choose_spec).trans
      (h'.trans (Subtype.ext M.property.choose_spec.choose_spec.symm))
  · intro L
    obtain ⟨i,d,hL⟩ := L.property
    refine ⟨orderedLiftedWall Γ a i (f.symm d),?_⟩
    change originalTransportedWallFun Γ Λ a b f (orderedLiftedWall Γ a i (f.symm d)) = L
    rw [originalTransportedWallFun_ordered Γ Λ a b ha hb f hf,f.apply_symm_apply]
    exact Subtype.ext hL.symm

/-- The wall transport is the original operation on a named physical lift. -/
theorem originalTransportedWallEquiv_ordered (i : Fin m) (d : Deck Γ) :
    originalTransportedWallEquiv Γ Λ a b ha hb f hf (orderedLiftedWall Γ a i d) =
      orderedLiftedWall Λ b i (f d) := originalTransportedWallFun_ordered Γ Λ a b ha hb f hf i d

/-- Literal equivariance on all original lifted walls. -/
theorem originalTransportedWallEquiv_moveWall (g : Deck Γ) (L : LiftedWall Γ a) :
    originalTransportedWallEquiv Γ Λ a b ha hb f hf (moveWall Γ a g L) =
      moveWall Λ b (f g) (originalTransportedWallEquiv Γ Λ a b ha hb f hf L) := by
  obtain ⟨i,d,hL⟩ := L.property
  have he : orderedLiftedWall Γ a i d = L := Subtype.ext hL.symm
  rw [← he,moveWall_orderedLiftedWall,originalTransportedWallEquiv_ordered,
    originalTransportedWallEquiv_ordered,moveWall_orderedLiftedWall,map_mul]

end WP.V5.Local.CutTree
