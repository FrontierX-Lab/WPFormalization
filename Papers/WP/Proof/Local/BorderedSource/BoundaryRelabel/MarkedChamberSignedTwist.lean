import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberCuffEmbedding
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction

/-! Actual ambient twists act on the restricted original chamber chart
with the signed, literal primitive twist parameter. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource

/-- The actual original chamber marking identifies both native
side stabilizers at an internal cuff of the same original cut component. -/
theorem original_marked_cut_chamber_cuff_stabilizers_embed
    {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup}
    {n k m : ℕ} {P : PeripheralSystem S.val (n+k)}
    {Q : PeripheralSystem Γ n} {B : BoundarySystem Γ k}
    (M : CoreMarking S Γ P Q B) (hSub : Deck Γ ≤ Deck R.val)
    (cut : Fin m → PSLAxis R.val) (c : CutTree.Vertex R.val cut)
    (hGroup : (markedChamberDeckEmbedding (R := R) M hSub).range =
      CutTree.componentStabilizer R.val cut c)
    (a : PSLAxis S.val) (b : PSLAxis R.val) (D : CutSides a) (E : CutSides b)
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (hAxis : M.plane '' axisWall a = axisWall b)
    (hInside : axisWall b ⊆ CutTree.componentRegion R.val cut c) :
    let i := markedChamberDeckEmbedding (R := R) M hSub
    (((componentStabilizer a D.left).map i ≤ componentStabilizer b E.left) ∧
      ((componentStabilizer a D.right).map i ≤ componentStabilizer b E.right)) ∨
    (((componentStabilizer a D.left).map i ≤ componentStabilizer b E.right) ∧
      ((componentStabilizer a D.right).map i ≤ componentStabilizer b E.left)) := by
  let i := markedChamberDeckEmbedding (R := R) M hSub
  let C := CutTree.componentRegion R.val cut c
  have hOpen : IsOpen C := CutTree.componentRegion_isOpen R.val cut c
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe c
  have hConn : IsPreconnected C := by
    change IsPreconnected (CutTree.componentRegion R.val cut c)
    rw [CutTree.componentRegion_eq_componentIn R.val cut c x hx]
    exact isPreconnected_connectedComponentIn
  apply marked_chamber_cuff_stabilizers_embed R.val S.val a b D E hb i M.plane
    (fun d z => M.equivariant d z) hAxis C hOpen hConn hInside
  · intro d
    apply (CutTree.mem_componentStabilizer_iff_region R.val cut c (i d)).mp
    rw [←hGroup]
    exact ⟨d,rfl⟩
  · intro d hd
    apply disjoint_left.mpr
    intro z hz hZd
    have hZ : z ∈ CutTree.componentRegion R.val cut (CutTree.componentAction R.val cut d c) := by
      rwa [CutTree.componentRegion_move]
    apply hd
    rw [hGroup]
    exact (CutTree.mem_componentStabilizer_iff R.val cut c d).mpr (hZ.2.symm.trans hz.2)

/-- The actual subgroup restriction intertwines a physical ambient
twist and the genuine local separating FN twist, allowing the two
orientations and either naming of the local shores. -/
theorem original_marked_chamber_signed_twist_coordinate
    {R S : CofiniteSurfaceGroup} {n g m h : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val m}
    {L : Fin n → ℝ} {M : Fin m → ℝ}
    (D : ReferencePants R P g) (E : ReferencePants S Q h)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h m))
    (J : Deck S.val →* Deck R.val) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hDeck : J (E.axis j).deck = (D.axis i).deck^s) (flip : Bool)
    (hLeft : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).left,
      J d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).right,
      J d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right))
    (hSep : SeparatingPresentation.{0} (E.sides j))
    (C : BorderedWP.ClassicalFNCoordinates E M)
    (rho tau : BorderedWP.MarkedRepresentation P L)
    (u v : BorderedWP.MarkedRepresentation Q M)
    (hu : u.val = restrictMarkedHolonomy J rho.val) (hv : v.val = restrictMarkedHolonomy J tau.val)
    (t : ℝ) (ht : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    C.chart (BorderedWP.toMarkedClass v) =
      borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u))
        (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  have ⟨A,hA⟩ : ∃ F, SeparatingTwistRelation (D.sides i) rho.val tau.val F t := by
    obtain ⟨F,hf | hg⟩ := ht
    · exact ⟨F,hf.2⟩
    · obtain ⟨S',_,hf⟩ := hg
      exact ⟨F,cut_side_readout_of_nonseparatingTwistRelation S' rho.val tau.val F t hf⟩
  obtain ⟨K,d,hMove⟩ := relative_separating_physical_twist_restrict (D.sides i) (E.sides j)
    J s hs hDeck flip hLeft hRight rho.val tau.val A t hA
  let t' := if flip then -((s : ℝ)*t) else (s : ℝ)*t
  let w : Representation S := ⟨(MulAut.conj d).toMonoidHom.comp v.val.hom⟩
  have hLocal : SeparatingTwistRelation (E.sides j) u.val w K t' := by
    rw [hu]
    change SeparatingTwistRelation (E.sides j) _ ⟨(MulAut.conj d).toMonoidHom.comp v.val.hom⟩ K t'
    rw [hv]
    exact hMove
  obtain ⟨eta,hEta,_⟩ := C.physicalTwists u j t'
  have hCoord : C.chart (BorderedWP.toMarkedClass eta) =
      borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u)) t' :=
    Subtype.ext (C.actualTwist _ _ _ _ hEta)
  obtain ⟨P',hEta' | hBad⟩ := hEta
  swap
  · obtain ⟨S',_,_⟩ := hBad
    exact (hSep.1 S'.stableLetter S'.sideImage).elim
  have hEqFrame : physicalAxisTranslation P' t' = physicalAxisTranslation K t' :=
    actual_twist_translation_eq_of_normalizations P' K _ hEta'.2.1.1
      (hEta'.2.1.2.symm.trans hLocal.1.2) t'
  have hEq : eta.val.hom = w.hom := separating_hom_eq_of_same_side_values
    (E.sides j) hSep _ _
    (fun x => (hEta'.2.2.1 x).trans (hLocal.2.1 x).symm)
    (fun x => by rw [hEta'.2.2.2 x,hEqFrame]; exact (hLocal.2.2 x).symm)
  have hClass : BorderedWP.toMarkedClass v = BorderedWP.toMarkedClass eta := by
    apply Quot.sound
    refine ⟨d⁻¹,fun x => ?_⟩
    rw [hEq]
    change d*v.val.hom x*d⁻¹ = (d⁻¹)⁻¹*v.val.hom x*d⁻¹
    rw [inv_inv]
  rw [hClass]
  exact hCoord

#print axioms original_marked_cut_chamber_cuff_stabilizers_embed
#print axioms original_marked_chamber_signed_twist_coordinate

end WP.V5.BoundaryRelabelProposal
