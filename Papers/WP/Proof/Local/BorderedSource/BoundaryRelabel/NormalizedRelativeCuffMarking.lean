import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFinitePeripheralSigns

/-! The actual relative cuff marking can be based on the original
selected lifts, so both literal side groups are transported at once. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.CuspOpening
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.External.ShortComplementaryRegionGeometry

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => FilledPoint l.group
local notation "root" => newPoint l.group (peripheralCuspClassEquiv R.val l P (Fin.last n))
local notation "T" => {p : Q // p ≠ root}
local notation "mark[" D ";" i "]" => D (labelInPlane P l i)

/-- After basing the lift at the literal selected cuff, the relative
marking sends the actual primitive and both actual stabilizers to
their corresponding new side, including a possible side exchange. -/
theorem original_normalized_cuff_relabelling_of_marked_partitions
    (D : T ≃ₜ ℂ) (a b : PSLAxis R.val) (U : CutSides a) (V : CutSides b)
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (σ₀ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin (n+1)))
    (hLast : σ (Fin.last n) = Fin.last n)
    (hFinite : ∀ i, σ i.castSucc = (σ₀ i).castSucc)
    (A : DiskBoundedBy (referenceAxisPlaneLoop P l (liftHomeomorph R.val l) D a))
    (B : DiskBoundedBy (referenceAxisPlaneLoop P l (liftHomeomorph R.val l) D b))
    (hSide : ∀ i, mark[D;i] ∈ interior (range A.map) ↔ mark[D;σ₀ i] ∈ interior (range B.map)) :
    ∃ (r : PeripheralRelabelling P σ) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ r.deck a.deck = b.deck^s ∧
      (((componentStabilizer a U.left).map r.deck.toMonoidHom = componentStabilizer b V.left ∧
        (componentStabilizer a U.right).map r.deck.toMonoidHom = componentStabilizer b V.right) ∨
      ((componentStabilizer a U.left).map r.deck.toMonoidHom = componentStabilizer b V.right ∧
        (componentStabilizer a U.right).map r.deck.toMonoidHom = componentStabilizer b V.left)) := by
  obtain ⟨r,d,s,hs,hWord,hLine⟩ := original_relative_cuff_relabelling_of_marked_partitions
    P l D a b σ₀ σ hLast hFinite A B hSide
  let e := r.deck.trans (MulAut.conj d⁻¹)
  let F := r.lift.trans (Homeomorph.smul ((d : PSL2)⁻¹))
  have hE (g : Deck R.val) : e g = d⁻¹ * r.deck g * d := by
    simp only [e,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv]
  have hEquiv (g : Deck R.val) (z : ℍ) : F ((g : PSL2) • z) = (e g : PSL2) • F z := by
    rw [hE]
    change (d : PSL2)⁻¹ • r.lift ((g : PSL2) • z) =
      ((d : PSL2)⁻¹ *(r.deck g : PSL2) * (d : PSL2)) • ((d : PSL2)⁻¹ • r.lift z)
    rw [r.lift_equivariant]
    simp only [mul_smul,smul_inv_smul]
  have hLabels (i : Fin (n+1)) : pslConjugateOrInverse (P.generator (σ i)) (e (P.generator i)) := by
    obtain ⟨k,hk | hk⟩ := r.peripheral i
    · refine ⟨d⁻¹*k,Or.inl ?_⟩
      rw [hE,hk]
      group
    · refine ⟨d⁻¹*k,Or.inr ?_⟩
      rw [hE,hk]
      group
  have hAxis : F '' axisWall a = axisWall b := by
    change (fun z : ℍ => (d : PSL2)⁻¹ • r.lift z) '' axisWall a = _
    rw [← image_image,hLine,image_image]
    simp only [inv_smul_smul,image_id']
  have hF : IsotopicToIdentity F :=
    opening_isotopy_trans r.lift_isotopy (psl_smul_isotopicToIdentity _)
  let r' : PeripheralRelabelling P σ := ⟨e,hLabels,F,hF,hEquiv⟩
  have hWord' : r'.deck a.deck = b.deck^s := by
    change e a.deck = _
    rw [hE,hWord]
    group
  refine ⟨r',s,hs,hWord',?_⟩
  rcases actual_normalized_cuff_side_regions_transport R.val a b U V hb F e hEquiv hAxis with h | h
  · exact Or.inl ⟨actual_cuff_region_stabilizer_transport R.val a b _ _ _ _ hEquiv h.1,
      actual_cuff_region_stabilizer_transport R.val a b _ _ _ _ hEquiv h.2⟩
  · exact Or.inr ⟨actual_cuff_region_stabilizer_transport R.val a b _ _ _ _ hEquiv h.1,
      actual_cuff_region_stabilizer_transport R.val a b _ _ _ _ hEquiv h.2⟩

#print axioms original_normalized_cuff_relabelling_of_marked_partitions

end WP.V5.BoundaryRelabelProposal
