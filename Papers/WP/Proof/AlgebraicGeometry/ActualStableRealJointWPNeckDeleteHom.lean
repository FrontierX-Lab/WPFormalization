import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmoothDeletion

/-! The group morphism induced by filling the first cusp and its effect on all peripheral words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

theorem delete_hom : ∃ q : β →* β₀,
    (∀ a, pslConjugateOrInverse ((P₁).generator 0) a → q a = 1) ∧
    ∀ t : Fin n, ∀ b, pslConjugateOrInverse ((P₁).generator t.succ) b →
      pslConjugateOrInverse ((P₀).generator t) (q b) := by
  obtain ⟨C,hC,B,hB⟩ := smooth_deletion h
  obtain ⟨ρ,e⟩ := uniformizes h₁ B.source
  obtain ⟨τ,f⟩ := uniformizes h C
  obtain ⟨H,hH,he⟩ := forget_lift h B e f
  choose d hd using Deletion.deck_action h B e f H hH.continuous he
  let z₀ := UpperHalfPlane.I
  let D : β →* (Δ τ) := {
    toFun := d
    map_one' := by
      apply IsCancelSMul.right_cancel _ _ (H z₀)
      rw [one_smul]
      exact ((hd 1 z₀).symm.trans (by simp))
    map_mul' := by
      intro a b
      apply IsCancelSMul.right_cancel _ _ (H z₀)
      rw [mul_smul]
      have hu := hd (a*b) z₀
      rw [map_mul,mul_smul,hd,hd] at hu
      exact hu.symm }
  refine ⟨(lift τ).symm.toMonoidHom.comp D,fun a ha => ?_,fun t b hb => ?_⟩
  · have hu : d a = 1 := by
      apply IsCancelSMul.right_cancel _ _ (H z₀)
      rw [one_smul]
      exact (hd a z₀).symm.trans (Deletion.forgotten h B e f H hH.continuous he a ha z₀)
    change (lift τ).symm (d a) = 1
    rw [hu,map_one]
  obtain ⟨c,⟨v,hv⟩,hc⟩ := Deletion.retained h B e f H hH.continuous he t b hb
  have hu : d b = c :=
    IsCancelSMul.right_cancel _ _ (H z₀) ((hd b z₀).symm.trans (hc z₀))
  have hw : (word τ t).val = lift τ ((P₀).generator t) := by
    apply IsCancelSMul.right_cancel _ _ z₀
    change (word τ t).val.val • z₀ = (lift τ ((P₀).generator t)).val • z₀
    rw [lift_smul,← word_deck]
    rfl
  change pslConjugateOrInverse _ ((lift τ).symm (d b))
  rw [hu]
  rw [hw] at hv
  refine ⟨(lift τ).symm v,?_⟩
  rcases hv with rfl|rfl
  · exact Or.inl (by simp only [map_mul,map_inv,MulEquiv.symm_apply_apply])
  exact Or.inr (by simp only [map_mul,map_inv,MulEquiv.symm_apply_apply])


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
