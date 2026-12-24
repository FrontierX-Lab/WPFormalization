import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedBasedCutTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! An oriented geometric stabilizer admits a based marking fixing
the primitive and both literal sides of the physical cuff. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource

variable (R : CofiniteSurfaceGroup) {n : ℕ} (P : PeripheralSystem R.val n)
  (A : PSLAxis R.val) (U : CutSides A)
  (hSimple : InjOn (projection R.val ∘ A.axis) (Ico 0 A.period))

local notation "Γ" => R.val
local notation "B" => fun _ : Fin 1 => A
local notation "V" => Vertex Γ B
local notation "c" => actualSingleCutComponentEquiv Γ A
local notation "L" => (c) U.left
local notation "S" => (c) U.right

include hSimple in
/-- Normalize a positive original cuff marking by one actual deck
change. The physical side stabilizers and the exact HNN stable-letter
coset are then fixed. -/
theorem original_positive_cuff_normalized_marking
    (f : MulAut (Deck Γ)) (hf : GeometricMarkingChange P f)
    (d : Deck Γ) (hd : f A.deck = d*A.deck*d⁻¹) :
    let g : MulAut (Deck Γ) := (MulAut.conj d⁻¹)*f
    g A.deck = A.deck ∧
    (∀ e ∈ FN.componentStabilizer A U.left, g e ∈ FN.componentStabilizer A U.left) ∧
    (∀ e ∈ FN.componentStabilizer A U.right, g e ∈ FN.componentStabilizer A U.right) ∧
    ∀ (T : NonseparatingSides U), T.stableLetter⁻¹ * g T.stableLetter ∈ FN.componentStabilizer A U.left := by
  intro g
  have hCut : IsSimpleCut Γ B := ⟨fun _ => hSimple,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨_,F,hF,hDeck⟩ := hf
  obtain ⟨E,hE,_,hSide⟩ :=
    exists_original_oriented_cut_halfSide_transport Γ B hCut R.property.2 0
      f (fun _ => d) (fun _ => hd) F hF hDeck
  let W := orderedLiftedWall Γ B 0 1
  have hW : W.val = axisWall A := by
    simp only [W,orderedLiftedWall,Subgroup.coe_one,one_smul,image_id',axisWall]
  have hL : W.val ⊆ frontier (componentRegion Γ B L) := by
    rw [hW,actualSingleCutComponentEquiv_region]
    exact U.leftFrontier
  have hS : W.val ⊆ frontier (componentRegion Γ B S) := by
    rw [hW,actualSingleCutComponentEquiv_region]
    exact U.rightFrontier
  have hRet (v : V) (h : W.val ⊆ frontier (componentRegion Γ B v)) : E v = d • v := by
    simpa only [map_one,one_mul,inv_one,mul_one] using hSide 0 1 v h
  let E' := E.trans (MulAction.toPerm (d⁻¹ : Deck Γ))
  have hE' (e : Deck Γ) (v : V) : E' (e • v) = g e • E' v := by
    change d⁻¹ • E (e • v) = (d⁻¹*f e*(d⁻¹)⁻¹) • (d⁻¹ • E v)
    rw [hE,mul_smul,mul_smul,inv_smul_smul]
  have hFix (v : V) (h : W.val ⊆ frontier (componentRegion Γ B v)) : E' v = v := by
    change d⁻¹ • E v = v
    rw [hRet v h,inv_smul_smul]
  have hOn (q : FN.CutComponent A) (h : W.val ⊆ frontier (componentRegion Γ B ((c) q))) :
      ∀ e ∈ FN.componentStabilizer A q, g e ∈ FN.componentStabilizer A q := by
    intro e he
    rw [←actualSingleCutComponentEquiv_stabilizer] at he ⊢
    change e • (c) q = (c) q at he
    change g e • (c) q = (c) q
    have he' := hE' e ((c) q)
    rw [he,hFix _ h] at he'
    exact he'.symm
  refine ⟨?_,hOn U.left hL,hOn U.right hS,fun T => ?_⟩
  · change d⁻¹ * f A.deck * (d⁻¹)⁻¹ = A.deck
    rw [hd]
    group
  · rw [←actualSingleCutComponentEquiv_stabilizer]
    have hMove : T.stableLetter • L = S := by
      apply componentRegion_injective Γ B
      change componentRegion Γ B (componentAction Γ B T.stableLetter L) = _
      rw [componentRegion_move,actualSingleCutComponentEquiv_region,actualSingleCutComponentEquiv_region]
      exact T.sideImage
    have hMove' := hE' T.stableLetter L
    rw [hMove,hFix S hS,hFix L hL] at hMove'
    change (T.stableLetter⁻¹ * g T.stableLetter) • L = L
    rw [mul_smul,←hMove',←hMove,inv_smul_smul]

end WP.V5.Local.CutTree
