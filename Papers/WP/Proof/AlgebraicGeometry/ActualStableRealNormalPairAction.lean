import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBasedPair

/-! The actual marking quotient acts on pairs and their ordered lengths descend. -/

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

def actAut : M.geometricAut →* Equiv.Perm V where
  toFun φ := ⟨map φ.val, map (φ.val⁻¹),
    fun x => by rw [← map_mul', inv_mul_cancel, map_id],
    fun x => by rw [← map_mul', mul_inv_cancel, map_id]⟩
  map_one' := Equiv.ext fun x => map_id x
  map_mul' a b := Equiv.ext fun x => map_mul' a.val b.val x

def actClass : MappingClass P M →* Equiv.Perm V := by
  let _ : M.inner.Normal := M.inner_normal
  refine QuotientGroup.lift M.inner (actAut M) (fun φ h => ?_)
  obtain ⟨d, hd⟩ := (M.inner_mem φ).mp h
  apply Equiv.ext
  intro x
  change map φ.val x = x
  rw [hd, map_conj]

instance labelAction : MulAction (MappingClass P M) V := MulAction.compHom V (actClass M)

theorem smul_label (a : M.geometricAut) (x y : Deck R.val) :
    mappingClassOf P M a • label x y = label (a.val x) (a.val y) := rfl

def lengths (ρ : BorderedWP.MarkedRepresentation P L) : V → ℝ × ℝ :=
  Quotient.lift (fun p : Deck R.val × Deck R.val =>
    (physicalLength (ρ.val.hom p.2), physicalLength (ρ.val.hom (p.2 * p.1)))) (by
      rintro p q ⟨a, h, k⟩
      have ht : q.2 * q.1 = a * (p.2 * p.1) * a⁻¹ := by rw [h,k]; group
      rw [ht, k]
      simp only [map_mul, map_inv, physicalLength_conjugate])

end BasedPair

end WP.Geometry.HyperbolicGaps.Normal
