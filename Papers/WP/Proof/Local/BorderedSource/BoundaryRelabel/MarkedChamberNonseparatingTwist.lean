import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberSignedTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwistCoordinates

/-! An actual ambient physical twist restricts to its original retained
chamber at an interior nonseparating cuff. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource WP.V5.Local.Statements

/-- The same ambient physical twist acts on the marked child coordinates.
The stable letter is the one carried by the actual chamber inclusion. -/
theorem original_marked_chamber_nonseparating_twist_coordinate
    {R S : CofiniteSurfaceGroup} {n g m h : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val m}
    {L : Fin n → ℝ} {M : Fin m → ℝ}
    (D : ReferencePants R P g) (E : ReferencePants S Q h)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h m))
    (A : NonseparatingSides (D.sides i)) (B : NonseparatingSides (E.sides j))
    (hB : NonseparatingPresentation.{0} B)
    (J : Deck S.val →* Deck R.val) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hDeck : J (E.axis j).deck = (D.axis i).deck^s) (flip : Bool)
    (hLeft : ∀ d ∈ componentStabilizer (E.axis j) (E.sides j).left,
      J d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hWord : (if flip then A.stableLetter else A.stableLetter⁻¹) * J B.stableLetter ∈
      componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (C : BorderedWP.ClassicalFNCoordinates E M)
    (rho tau : BorderedWP.MarkedRepresentation P L)
    (u v : BorderedWP.MarkedRepresentation Q M)
    (hu : u.val = restrictMarkedHolonomy J rho.val) (hv : v.val = restrictMarkedHolonomy J tau.val)
    (t : ℝ) (ht : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    C.chart (BorderedWP.toMarkedClass v) =
      borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u))
        (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  let t' := if flip then -((s : ℝ)*t) else (s : ℝ)*t
  obtain ⟨P₀,hBad | ⟨A₀,_,hTauA⟩⟩ := ht
  · exact (hBad.1.1 A.stableLetter A.sideImage).elim
  have hTw := nonseparating_twist_change_stable_letter A₀ A
    (physical_nonseparating_stable_letters_same_coset A₀ A) rho.val tau.val P₀ t hTauA
  obtain ⟨P₁,d,hMoved⟩ := relative_nonseparating_physical_twist_transport A B
    J s hs hDeck flip hLeft hWord rho.val tau.val P₀ t hTw
  let w : Representation S := ⟨(MulAut.conj d).toMonoidHom.comp v.val.hom⟩
  have hLocal : NonseparatingTwistRelation B u.val w P₁ t' := by
    rw [hu]
    change NonseparatingTwistRelation B _ ⟨(MulAut.conj d).toMonoidHom.comp v.val.hom⟩ P₁ t'
    rw [hv]
    exact hMoved
  obtain ⟨eta,hEta,_⟩ := C.physicalTwists u j t'
  have hNew : C.chart (BorderedWP.toMarkedClass eta) =
      borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u)) t' :=
    Subtype.ext (C.actualTwist _ _ _ _ hEta)
  obtain ⟨Q₀,hBad | ⟨B₀,_,hEtaQ⟩⟩ := hEta
  · exact (hBad.1.1 B.stableLetter B.sideImage).elim
  have hEtaB := nonseparating_twist_change_stable_letter B₀ B
    (physical_nonseparating_stable_letters_same_coset B₀ B) u.val eta.val Q₀ t' hEtaQ
  have hEqFrame : physicalAxisTranslation Q₀ t' = physicalAxisTranslation P₁ t' :=
    actual_twist_translation_eq_of_normalizations Q₀ P₁ _ hEtaB.1.1
      (hEtaB.1.2.symm.trans hLocal.1.2) t'
  have hComp : eta.val.hom = w.hom := by
    apply nonseparating_hom_eq_of_same_component_values B hB _ _
    · rw [hEtaB.2.2,hEqFrame]
      exact hLocal.2.2.symm
    · intro a
      exact (hEtaB.2.1 a).trans (hLocal.2.1 a).symm
  have hRel : BorderedWP.toMarkedClass v = BorderedWP.toMarkedClass eta := by
    apply Quot.sound
    refine ⟨d⁻¹,fun a => ?_⟩
    rw [hComp]
    change d*v.val.hom a*d⁻¹ = (d⁻¹)⁻¹*v.val.hom a*d⁻¹
    rw [inv_inv]
  rw [hRel]
  exact hNew

end WP.V5.BoundaryRelabelProposal
