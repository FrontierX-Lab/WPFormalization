import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInternalCuffMatchedMarking
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberFineTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness

/-! Read the same restricted marked child point after rebasing its
literal inclusion for the parent chart's physical cuff frame. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

private theorem original_marked_child_rebase_representative
    {R S : CofiniteSurfaceGroup} {m : ℕ} {Q : PeripheralSystem S.val m} {M : Fin m → ℝ}
    (J : Deck S.val →* Deck R.val) (d : Deck R.val) (ρ : Representation R)
    (u : BorderedWP.MarkedRepresentation Q M) (hu : u.val = restrictMarkedHolonomy J ρ) :
    ∃ u' : BorderedWP.MarkedRepresentation Q M, BorderedWP.toMarkedClass u' = BorderedWP.toMarkedClass u ∧
      u'.val = restrictMarkedHolonomy ((MulAut.conj d).toMonoidHom.comp J) ρ := by
  obtain ⟨u',hClass,hHom⟩ := original_bordered_postconjugated_representative u (ρ.hom d)
  refine ⟨u',hClass,?_⟩
  apply (show Injective (fun x : Representation S => x.hom) from by
    rintro ⟨a⟩ ⟨b⟩ h
    exact congrArg Representation.mk h)
  ext e
  rw [hHom,hu]
  change ρ.hom d * ρ.hom (J e) * (ρ.hom d)⁻¹ = ρ.hom (d * J e * d⁻¹)
  rw [map_mul,map_mul,map_inv]

/-- The inherited child's original FN readout is signed covariant for
the parent chart's physical twist along this same original cuff, with a
single sign on every original boundary face. -/
theorem original_inherited_physical_cuff_coordinate_covariance
    {R S : CofiniteSurfaceGroup} {n g m h : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val m}
    (D : ReferencePants R P g) (E : ReferencePants S Q h)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h m))
    (J : Deck S.val →* Deck R.val)
    (hMatch : ∃ (d : Deck R.val) (s : ℤ) (flip : Bool), (s = 1 ∨ s = -1) ∧
      let J' := (MulAut.conj d).toMonoidHom.comp J
      J' (E.axis j).deck = (D.axis i).deck^s ∧
      (∀ g ∈ FN.componentStabilizer (E.axis j) (E.sides j).left,
        J' g ∈ FN.componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left)) ∧
      (∀ g ∈ FN.componentStabilizer (E.axis j) (E.sides j).right,
        J' g ∈ FN.componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right)) ∧
      ∀ g : Deck S.val,
        (fun z : ℍ => (g : PSL2) • z) '' FN.componentRegion (E.axis j) (E.sides j).left =
          FN.componentRegion (E.axis j) (E.sides j).right →
        (fun z : ℍ => (J' g : PSL2) • z) ''
            FN.componentRegion (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) =
          FN.componentRegion (D.axis i) (if flip then (D.sides i).left else (D.sides i).right))
    : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ {L : Fin n → ℝ} {M : Fin m → ℝ} (C : BorderedWP.ClassicalFNCoordinates E M)
        (ρ τ : BorderedWP.MarkedRepresentation P L) (u v : BorderedWP.MarkedRepresentation Q M),
        u.val = restrictMarkedHolonomy J ρ.val → v.val = restrictMarkedHolonomy J τ.val →
        ∀ t : ℝ, BorderedWP.PhysicalTwistRelation D i ρ τ t →
          C.chart (BorderedWP.toMarkedClass v) =
            borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u)) (ε*t) := by
  obtain ⟨d,s,flip,hs,hDeck,hLeft,hRight,hTransport⟩ := hMatch
  let ε : ℝ := if flip then -(s : ℝ) else (s : ℝ)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hs with hs | hs <;> cases flip <;> norm_num [ε,hs]
  refine ⟨ε,hε,fun {_L} {_M} C ρ τ u v hu hv t ht => ?_⟩
  obtain ⟨u',huClass,hu'⟩ := original_marked_child_rebase_representative J d ρ.val u hu
  obtain ⟨v',hvClass,hv'⟩ := original_marked_child_rebase_representative J d τ.val v hv
  have h := original_marked_chamber_internal_twist_coordinate D E i j
    ((MulAut.conj d).toMonoidHom.comp J) s hs hDeck flip hLeft hRight hTransport C ρ τ u' v' hu' hv' t ht
  rw [huClass,hvClass] at h
  cases flip <;> simpa only [ε,Bool.false_eq_true,ite_false,ite_true,neg_mul] using h

end WP.V5.GenuineChildCut
