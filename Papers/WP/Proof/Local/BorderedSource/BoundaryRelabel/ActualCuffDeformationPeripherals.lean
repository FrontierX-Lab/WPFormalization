import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Local.CuspLabels.Labels

/-! The original peripheral classes remain positively conjugate under
the literal single-cuff deformation of the actual deck representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels

/-- Every original labelled peripheral word belongs to a conjugate of
one of the actual selected sides. This works for a nonseparating cuff. -/
theorem original_peripheral_word_conjugates_into_actual_cuff_side
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (a : PSLAxis R.val) (D : CutSides a)
    (h : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) (i : Fin n) :
    ∃ d : Deck R.val,
      d⁻¹*P.generator i*d ∈ componentStabilizer a D.left ∨
      d⁻¹*P.generator i*d ∈ componentStabilizer a D.right := by
  let cut : Fin 1 → PSLAxis R.val := fun _ => a
  let H := actualSingleCutComponentEquiv R.val a
  let c := cuspVertex R.val cut P i
  have hp : P.generator i • c = c := cuspVertex_fixed R.val cut P i
  obtain ⟨_,_,_,_,hOrbits,_,_⟩ := actual_single_cuff_tree_readout R.val a D h
  rcases hOrbits c with ⟨d,hd⟩ | ⟨d,hd⟩
  · refine ⟨d,Or.inl ?_⟩
    rw [←actualSingleCutComponentEquiv_stabilizer R.val a D.left]
    change (d⁻¹*P.generator i*d) • (H D.left) = H D.left
    rw [mul_smul,mul_smul,hd,hp,←hd,inv_smul_smul]
  · refine ⟨d,Or.inr ?_⟩
    rw [←actualSingleCutComponentEquiv_stabilizer R.val a D.right]
    change (d⁻¹*P.generator i*d) • (H D.right) = H D.right
    rw [mul_smul,mul_smul,hd,hp,←hd,inv_smul_smul]

/-- The exact twist words preserve every native labelled peripheral
conjugacy class, including the direction of its primitive generator. -/
theorem original_cuff_deformation_preserves_peripheral_holonomies
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (a : PSLAxis R.val) (D : CutSides a)
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho sigma : Representation R) (A : SL(2,ℝ)) (t : ℝ)
    (hTwist : SeparatingTwistRelation D rho sigma A t ∨
      ∃ S : NonseparatingSides D, NonseparatingTwistRelation S rho sigma A t) :
    ∀ i, ∃ b : PSL2, sigma.hom (P.generator i) = b*rho.hom (P.generator i)*b⁻¹ := by
  have hSide : SeparatingTwistRelation D rho sigma A t := by
    rcases hTwist with h | ⟨S,h⟩
    · exact h
    · exact cut_side_readout_of_nonseparatingTwistRelation S rho sigma A t h
  intro i
  obtain ⟨d,hd⟩ := original_peripheral_word_conjugates_into_actual_cuff_side P a D hSimple i
  let w := d⁻¹*P.generator i*d
  have h : ∃ F : PSL2, sigma.hom w = F*rho.hom w*F⁻¹ := by
    rcases hd with hL | hR
    · exact ⟨1,by simpa only [one_mul,inv_one,mul_one] using hSide.2.1 ⟨w,hL⟩⟩
    · exact ⟨physicalAxisTranslation A t,hSide.2.2 ⟨w,hR⟩⟩
  obtain ⟨F,hF⟩ := h
  refine ⟨sigma.hom d*F*(rho.hom d)⁻¹,?_⟩
  rw [show P.generator i = d*w*d⁻¹ from by dsimp only [w]; group, map_mul,map_mul,map_inv,hF]
  have he : rho.hom (d*w*d⁻¹) = rho.hom d*rho.hom w*(rho.hom d)⁻¹ := by rw [map_mul,map_mul,map_inv]
  rw [he]
  group

#print axioms original_peripheral_word_conjugates_into_actual_cuff_side
#print axioms original_cuff_deformation_preserves_peripheral_holonomies

end WP.V5.BoundaryRelabelProposal
