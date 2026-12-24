import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTouchReverse

/-! Reversing a based return interchanges the ordered lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof


namespace BasedPair

open WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (M : GeometricMarkingGroup P)

local notation "V" => Label (Deck R.val)


def flipPair : V → V :=
  Quotient.map (fun p => (p.1,p.2⁻¹ * p.1⁻¹)) (by
    rintro p q ⟨d,h,k⟩
    exact ⟨d,h,by dsimp; rw [h,k]; group⟩)

theorem flip_pair (a b : Deck R.val) :
    flipPair (label a b) = label a (b⁻¹ * a⁻¹) := rfl

theorem flip_twice : Function.Involutive (flipPair (R := R)) := by
  intro p
  induction p using Quotient.inductionOn with
  | _ p =>
    change flipPair (flipPair (label p.1 p.2)) = label p.1 p.2
    rw [flip_pair,flip_pair,eq_comm,label_eq]
    exact ⟨p.1,by group,by group⟩

theorem flip_move (u : MappingClass P M) (p : V) : flipPair (u • p) = u • flipPair p := by
  let _ := M.inner_normal
  have hs : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨φ,rfl⟩ := hs u
  induction p using Quotient.inductionOn with
  | _ p =>
    change flipPair (_ • label p.1 p.2) = _ • flipPair (label p.1 p.2)
    rw [smul_label,flip_pair,flip_pair,smul_label,map_mul,map_inv,map_inv]

theorem length_inv (d : PSL2) : physicalLength d⁻¹ = physicalLength d := by
  unfold physicalLength
  apply congrArg sInf
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨d⁻¹ • z,by
      change dist (d⁻¹ • z) (d • d⁻¹ • z) = dist z (d⁻¹ • z)
      rw [smul_inv_smul, dist_comm]⟩
  rintro ⟨z,rfl⟩
  exact ⟨d • z,by
    change dist (d • z) (d⁻¹ • d • z) = dist z (d • z)
    rw [inv_smul_smul, dist_comm]⟩

theorem flip_lengths (ρ : BorderedWP.MarkedRepresentation P L) (p : V) :
    lengths ρ (flipPair p) = (lengths ρ p).swap := by
  induction p using Quotient.inductionOn with
  | _ p =>
    change (physicalLength (ρ.val.hom (p.2⁻¹ * p.1⁻¹)),
      physicalLength (ρ.val.hom (p.2⁻¹ * p.1⁻¹ * p.1))) =
      (physicalLength (ρ.val.hom (p.2 * p.1)),physicalLength (ρ.val.hom p.2))
    rw [inv_mul_cancel_right,map_inv,length_inv,← mul_inv_rev,map_inv,length_inv]
    have h : p.1 * p.2 = p.1 * (p.2 * p.1) * p.1⁻¹ := by group
    rw [h,map_mul,map_mul,map_inv,physicalLength_conjugate]

end BasedPair

end WP.Geometry.HyperbolicGaps.Normal
