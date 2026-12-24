import Papers.WP.Proof.Local.CutTree.NativeDualTree

/-! An original marking preserving the individual closed curve classes
permutes their genuine lifted axes equivariantly with the actual deck words. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- The true lift of a fixed original ordered edge under a prescribed deck map. -/
def orderedLiftedWall (i : Fin m) (d : Deck Γ) : LiftedWall Γ cut :=
  ⟨(fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis,i,d,rfl⟩

/-- The true downstairs curve trace of a named lifted wall. -/
theorem orderedLiftedWall_projection (i : Fin m) (d : Deck Γ) :
    projection Γ '' (orderedLiftedWall Γ cut i d).val = pslAxisTrace Γ (cut i) := by
  change projection Γ '' ((fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis) = _
  rw [Set.image_image]
  unfold pslAxisTrace
  congr 1
  funext z
  exact projection_smul Γ d z

/-- Deck translation moves an actual lifted wall by left multiplication. -/
theorem moveWall_orderedLiftedWall (g d : Deck Γ) (i : Fin m) :
    moveWall Γ cut g (orderedLiftedWall Γ cut i d) = orderedLiftedWall Γ cut i (g*d) := by
  apply Subtype.ext
  change (fun z : ℍ => (g : PSL2) • z) ''
    ((fun z : ℍ => (d : PSL2) • z) '' range (cut i).axis) = _
  rw [Set.image_image]
  simp only [orderedLiftedWall,Subgroup.coe_mul,mul_smul]

/-- Equality of two actual lifts of one labelled cut is precisely its
original cyclic stabilizer relation. -/
theorem orderedLiftedWall_eq_same_label_iff (i : Fin m) (d e : Deck Γ) :
    orderedLiftedWall Γ cut i d = orderedLiftedWall Γ cut i e ↔
      e⁻¹*d ∈ Subgroup.zpowers (cut i).deck := by
  let L := orderedLiftedWall Γ cut i 1
  have hS := wallStabilizer_eq_primitive_zpowers Γ cut L i 1 rfl
  simp only [one_mul,inv_one,mul_one] at hS
  rw [← hS,mem_wallStabilizer_iff_move,moveWall_orderedLiftedWall,mul_one]
  constructor
  · intro h
    have hmove := congrArg (moveWall Γ cut e⁻¹) h
    simpa only [moveWall_orderedLiftedWall,inv_mul_cancel] using hmove
  · intro h
    have hmove := congrArg (moveWall Γ cut e) h
    simpa only [L,moveWall_orderedLiftedWall,mul_inv_cancel_left,mul_one] using hmove

/-- Distinct actual ordered curves have no common lift. -/
theorem orderedLiftedWall_label_eq (hs : IsSimpleCut Γ cut) {i j : Fin m} {d e : Deck Γ}
    (h : orderedLiftedWall Γ cut i d = orderedLiftedWall Γ cut j e) : i = j := by
  by_contra hn
  have hP := congrArg (fun L : LiftedWall Γ cut => projection Γ '' L.val) h
  rw [orderedLiftedWall_projection,orderedLiftedWall_projection] at hP
  have hx : projection Γ ((cut i).axis 0) ∈ pslAxisTrace Γ (cut i) :=
    ⟨(cut i).axis 0,mem_range_self 0,rfl⟩
  exact Set.disjoint_left.mp (hs.2 i j hn) hx (hP ▸ hx)

variable (hs : IsSimpleCut Γ cut) (f : MulAut (Deck Γ)) (δ : Fin m → Deck Γ)
  (ε : Fin m → Bool)
  (hf : ∀ i, f (cut i).deck = δ i * (if ε i then (cut i).deck⁻¹ else (cut i).deck) * (δ i)⁻¹)

include hs hf

private theorem marked_orderedLiftedWall_eq_iff {i j : Fin m} {d e : Deck Γ} :
    orderedLiftedWall Γ cut i (f d*δ i) = orderedLiftedWall Γ cut j (f e*δ j) ↔
      orderedLiftedWall Γ cut i d = orderedLiftedWall Γ cut j e := by
  have hMem (k : Fin m) (x : Deck Γ) : (δ k)⁻¹*f x*δ k ∈ Subgroup.zpowers (cut k).deck ↔
      x ∈ Subgroup.zpowers (cut k).deck := by
    let F := f.trans (MulAut.conj (δ k)⁻¹)
    have hF : F (cut k).deck = if ε k then (cut k).deck⁻¹ else (cut k).deck := by
      change (δ k)⁻¹ * f (cut k).deck * ((δ k)⁻¹)⁻¹ = _
      rw [hf]
      group
    have hmap : (Subgroup.zpowers (cut k).deck).map F.toMonoidHom = Subgroup.zpowers (cut k).deck := by
      rw [MonoidHom.map_zpowers]
      change Subgroup.zpowers (F (cut k).deck) = _
      rw [hF]
      cases ε k <;> simp [Subgroup.zpowers_inv]
    have hx : (δ k)⁻¹*f x*δ k = F x := by
      change _ = (δ k)⁻¹*f x*((δ k)⁻¹)⁻¹
      rw [inv_inv]
    rw [hx]
    calc
      F x ∈ Subgroup.zpowers (cut k).deck ↔
          F x ∈ (Subgroup.zpowers (cut k).deck).map F.toMonoidHom := by rw [hmap]
      _ ↔ x ∈ Subgroup.zpowers (cut k).deck := by rw [Subgroup.mem_map_equiv,F.symm_apply_apply]
  constructor
  · intro h
    have hLabel := orderedLiftedWall_label_eq Γ cut hs h
    subst j
    rw [orderedLiftedWall_eq_same_label_iff] at h ⊢
    have he : (f e*δ i)⁻¹ * (f d*δ i) = (δ i)⁻¹*f (e⁻¹*d)*δ i := by simp only [map_mul,map_inv]; group
    rw [he,hMem] at h
    exact h
  · intro h
    have hLabel := orderedLiftedWall_label_eq Γ cut hs h
    subst j
    rw [orderedLiftedWall_eq_same_label_iff] at h ⊢
    have he : (f e*δ i)⁻¹ * (f d*δ i) = (δ i)⁻¹*f (e⁻¹*d)*δ i := by simp only [map_mul,map_inv]; group
    rwa [he,hMem]

private def markedLiftedWallFun (L : LiftedWall Γ cut) : LiftedWall Γ cut :=
  orderedLiftedWall Γ cut L.property.choose
    (f L.property.choose_spec.choose * δ L.property.choose)

private theorem markedLiftedWallFun_ordered (i : Fin m) (d : Deck Γ) :
    markedLiftedWallFun Γ cut f δ (orderedLiftedWall Γ cut i d) = orderedLiftedWall Γ cut i (f d*δ i) := by
  let L := orderedLiftedWall Γ cut i d
  apply (marked_orderedLiftedWall_eq_iff Γ cut hs f δ ε hf).mpr
  apply Subtype.ext
  exact L.property.choose_spec.choose_spec.symm

/-- The exact ordered cut axes under a geometric marking's true signed
primitive deck conjugacies. -/
def markedLiftedWallEquiv : LiftedWall Γ cut ≃ LiftedWall Γ cut := by
  let G := markedLiftedWallFun Γ cut f δ
  refine Equiv.ofBijective G ⟨?_,?_⟩
  · intro L M h
    have h' := (marked_orderedLiftedWall_eq_iff Γ cut hs f δ ε hf).mp h
    exact (Subtype.ext L.property.choose_spec.choose_spec).trans
      (h'.trans (Subtype.ext M.property.choose_spec.choose_spec.symm))
  · intro L
    obtain ⟨i,d,hL⟩ := L.property
    have he : orderedLiftedWall Γ cut i d = L := Subtype.ext hL.symm
    let x := f.symm (d*(δ i)⁻¹)
    refine ⟨orderedLiftedWall Γ cut i x,?_⟩
    rw [show G _ = markedLiftedWallFun Γ cut f δ _ from rfl,markedLiftedWallFun_ordered Γ cut hs f δ ε hf]
    have hx : f x*δ i = d := by simp [x]
    rwa [hx]

/-- The named primitive class and actual conjugating deck word determine
which genuine lifted wall is its image. -/
theorem markedLiftedWallEquiv_ordered (i : Fin m) (d : Deck Γ) :
    markedLiftedWallEquiv Γ cut hs f δ ε hf (orderedLiftedWall Γ cut i d) =
      orderedLiftedWall Γ cut i (f d*δ i) := markedLiftedWallFun_ordered Γ cut hs f δ ε hf i d

/-- The actual lifted-wall permutation satisfies the original equivariance law. -/
theorem markedLiftedWallEquiv_moveWall (g : Deck Γ) (L : LiftedWall Γ cut) :
    markedLiftedWallEquiv Γ cut hs f δ ε hf (moveWall Γ cut g L) =
      moveWall Γ cut (f g) (markedLiftedWallEquiv Γ cut hs f δ ε hf L) := by
  obtain ⟨i,d,hL⟩ := L.property
  have he : orderedLiftedWall Γ cut i d = L := Subtype.ext hL.symm
  rw [← he,moveWall_orderedLiftedWall,markedLiftedWallEquiv_ordered,
    markedLiftedWallEquiv_ordered,moveWall_orderedLiftedWall,map_mul,mul_assoc]

end WP.V5.Local.CutTree
