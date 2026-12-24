import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! Straightening one geometrically marked cuff preserves its original
vertex-group splitting and the stable-letter coset, with explicit shores. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource

variable {Γ : SurfaceGroup}

set_option maxHeartbeats 1400000 in
-- The proof compares the named physical components with the vertices of two actual singleton cuts.
/-- A marked change with the same literal primitive cuff word transports
both actual side groups and the exact stable-letter coset after straightening. -/
theorem actual_straightened_cuff_split_transport
    (a b : PSLAxis Γ) (A : CutSides a) (B : CutSides b)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (f : MulAut (Deck Γ)) (hf : b.deck = f a.deck) (hArea : area Γ univ ≠ ⊤)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f g : PSL2) • F z) :
    ∃ flip : Bool,
      (FN.componentStabilizer a A.left).map f.toMonoidHom =
        FN.componentStabilizer b (if flip then B.right else B.left) ∧
      (FN.componentStabilizer a A.right).map f.toMonoidHom =
        FN.componentStabilizer b (if flip then B.left else B.right) ∧
      (IsSeparatingCut A ↔ IsSeparatingCut B) ∧
      ∀ (S : NonseparatingSides A) (T : NonseparatingSides B),
        (if flip then T.stableLetter else T.stableLetter⁻¹) * f S.stableLetter ∈
          FN.componentStabilizer b (if flip then B.right else B.left) := by
  let a₀ : Fin 1 → PSLAxis Γ := fun _ => a
  let b₀ : Fin 1 → PSLAxis Γ := fun _ => b
  have hsa : IsSimpleCut Γ a₀ := ⟨fun _ => ha,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hsb : IsSimpleCut Γ b₀ := ⟨fun _ => hb,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨E,hE,hWall⟩ := exists_original_transported_chamber_equiv Γ Γ a₀ b₀ hsa hsb
    0 f (fun _ => hf) hArea F hF hAct
  let J := actualSingleCutComponentEquiv Γ a
  let K := actualSingleCutComponentEquiv Γ b
  let Wa := orderedLiftedWall Γ a₀ 0 1
  let Wb := orderedLiftedWall Γ b₀ 0 1
  have hWa : Wa.val = axisWall a := by
    simp only [Wa,orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall,a₀]
  have hWb : Wb.val = axisWall b := by
    simp only [Wb,orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall,b₀]
  have hTrans : originalTransportedWallEquiv Γ Γ a₀ b₀ hsa hsb f (fun _ => hf) Wa = Wb := by
    dsimp only [Wa,Wb]
    rw [originalTransportedWallEquiv_ordered,map_one]
  have hFL (c : CutComponent a) (hc : axisWall a ⊆ frontier (FN.componentRegion a c)) :
      Wb.val ⊆ frontier (CutTree.componentRegion Γ b₀ (E (J c))) := by
    rw [←hTrans]
    apply (hWall (J c) Wa).mp
    rwa [hWa,actualSingleCutComponentEquiv_region]
  have hFR (c : CutComponent b) (hc : axisWall b ⊆ frontier (FN.componentRegion b c)) :
      Wb.val ⊆ frontier (CutTree.componentRegion Γ b₀ (K c)) := by
    rwa [hWb,actualSingleCutComponentEquiv_region]
  have hNeA : J A.left ≠ J A.right := (actual_single_cuff_tree_readout Γ a A ha).2.1.1
  have hNeB : K B.left ≠ K B.right := (actual_single_cuff_tree_readout Γ b B hb).2.1.1
  have hPair := same_wall_neighbor_pairs Γ b₀ hsb Wb (fun h => hNeA (E.injective h)) hNeB
    (hFL A.left A.leftFrontier) (hFL A.right A.rightFrontier)
    (hFR B.left B.leftFrontier) (hFR B.right B.rightFrontier)
  obtain ⟨flip,hL,hR⟩ : ∃ flip : Bool,
      E (J A.left) = K (if flip then B.right else B.left) ∧
      E (J A.right) = K (if flip then B.left else B.right) := by
    rcases hPair with h | h
    · exact ⟨false,h.1,h.2⟩
    · exact ⟨true,h.1,h.2⟩
  have hStab (c : CutComponent a) (d : CutComponent b) (hd : E (J c) = K d) :
      (FN.componentStabilizer a c).map f.toMonoidHom = FN.componentStabilizer b d := by
    rw [←actualSingleCutComponentEquiv_stabilizer Γ a c,
      ←actualSingleCutComponentEquiv_stabilizer Γ b d]
    ext x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨z,hz,he⟩
      have hzy : z = y := f.injective he
      subst z
      change componentAction Γ b₀ (f y) (K d) = K d
      rw [←hd,←hE]
      exact congrArg E hz
    · intro h
      refine ⟨y,?_,rfl⟩
      apply E.injective
      change E (componentAction Γ a₀ y (J c)) = E (J c)
      rw [hE,hd]
      exact h
  have hDeckA (d : Deck Γ) (c e : CutComponent a) :
      (fun z : ℍ => (d : PSL2) • z) '' FN.componentRegion a c = FN.componentRegion a e ↔
        componentAction Γ a₀ d (J c) = J e := by
    rw [←actualSingleCutComponentEquiv_region Γ a c,←actualSingleCutComponentEquiv_region Γ a e,
      ←CutTree.componentRegion_move]
    exact (CutTree.componentRegion_injective Γ a₀).eq_iff
  have hDeckB (d : Deck Γ) (c e : CutComponent b) :
      (fun z : ℍ => (d : PSL2) • z) '' FN.componentRegion b c = FN.componentRegion b e ↔
        componentAction Γ b₀ d (K c) = K e := by
    rw [←actualSingleCutComponentEquiv_region Γ b c,←actualSingleCutComponentEquiv_region Γ b e,
      ←CutTree.componentRegion_move]
    exact (CutTree.componentRegion_injective Γ b₀).eq_iff
  have hNear (d : Deck Γ) :
      componentAction Γ a₀ d (J A.left) = J A.right ↔
      componentAction Γ b₀ (f d) (K (if flip then B.right else B.left)) =
        K (if flip then B.left else B.right) := by
    rw [←hL,←hR,←hE]
    exact E.injective.eq_iff.symm
  have hReverse (d : Deck Γ) (c e : Vertex Γ b₀) :
      componentAction Γ b₀ d c = e → componentAction Γ b₀ d⁻¹ e = c := by
    intro h
    rw [←h,←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply]
  have hSep : IsSeparatingCut A ↔ IsSeparatingCut B := by
    constructor
    · intro h d hd
      cases flip
      · obtain ⟨x,hx⟩ := f.surjective d
        apply h x
        apply (hDeckA x A.left A.right).mpr
        apply (hNear x).mpr
        simpa only [Bool.false_eq_true,ite_false,hx] using (hDeckB d B.left B.right).mp hd
      · obtain ⟨x,hx⟩ := f.surjective d⁻¹
        apply h x
        apply (hDeckA x A.left A.right).mpr
        apply (hNear x).mpr
        simpa only [ite_true,hx] using hReverse d _ _ ((hDeckB d B.left B.right).mp hd)
    · intro h d hd
      have he := (hNear d).mp ((hDeckA d A.left A.right).mp hd)
      cases flip
      · exact h (f d) ((hDeckB (f d) B.left B.right).mpr he)
      · exact h (f d)⁻¹ ((hDeckB (f d)⁻¹ B.left B.right).mpr (hReverse _ _ _ he))
  refine ⟨flip,hStab _ _ hL,hStab _ _ hR,hSep,fun S T => ?_⟩
  have hS := (hNear S.stableLetter).mp ((hDeckA _ _ _).mp S.sideImage)
  have hT := (hDeckB T.stableLetter B.left B.right).mp T.sideImage
  rw [←actualSingleCutComponentEquiv_stabilizer]
  cases flip
  · simp only [Bool.false_eq_true,ite_false] at hS
    change componentAction Γ b₀ (T.stableLetter⁻¹ * f S.stableLetter) (K B.left) = K B.left
    rw [map_mul,Equiv.Perm.mul_apply,hS]
    exact hReverse _ _ _ hT
  · simp only [ite_true] at hS
    change componentAction Γ b₀ (T.stableLetter * f S.stableLetter) (K B.right) = K B.right
    rw [map_mul,Equiv.Perm.mul_apply,hS]
    exact hT

end WP.V5.BoundaryRelabelProposal
