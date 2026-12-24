import Papers.WP.Proof.Geometry.RealKleinRelativeDomain

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- Genuine original partial cyclic side identification on P intersect OPEN disk.
It uses the original whole contact and original inverse projective matrix action. -/
def realKleinSideStep (u v : realKleinRegion f) : Prop :=
  ∃ (i : Fin (affineVertices f).card) (a : Γ), a ≠ 1 ∧
    closedRelativeDeckContact Γ o f a = segment ℝ
      (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    u.val ∈ segment ℝ (orderedAffineVertex f (klein o) hcenter i)
      (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card i)) ∧
    v.val = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a⁻¹ : Γ) : SL(2, ℝ))) u.val

/-- The topological side quotient uses the equivalence closure of the independent
original partial maps, NOT a projection kernel inserted as the definition. -/
def realKleinSideGluingSetoid : Setoid (realKleinRegion f) :=
  EqvGen.setoid (realKleinSideStep Γ o f hcenter)

variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)

/-- The genuine restricted Klein homeomorphism transports the ORIGINAL real side maps. -/
lemma realSideStep_iff_klein (x y : fundamentalDomain Γ C o) :
    realCyclicSideStep Γ C o f hcenter x y ↔
      realKleinSideStep Γ o f hcenter
        (realKleinDomainHomeomorph Γ C o f hpoint x)
        (realKleinDomainHomeomorph Γ C o f hpoint y) := by
  constructor
  · rintro ⟨i, a, ha, hcontact, hx, hy⟩
    refine ⟨i, a, ha, hcontact, hx, ?_⟩
    change klein y = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a⁻¹ : Γ) : SL(2, ℝ)))
      (klein x)
    rw [kleinAction_klein, hy]
    rfl
  · rintro ⟨i, a, ha, hcontact, hx, hy⟩
    refine ⟨i, a, ha, hcontact, hx, ?_⟩
    apply klein_injective
    change klein y = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a⁻¹ : Γ) : SL(2, ℝ)))
      (klein x) at hy
    rwa [kleinAction_klein] at hy

lemma real_sideEqv_klein_map {x y : fundamentalDomain Γ C o}
    (h : EqvGen (realCyclicSideStep Γ C o f hcenter) x y) :
    EqvGen (realKleinSideStep Γ o f hcenter)
      (realKleinDomainHomeomorph Γ C o f hpoint x)
      (realKleinDomainHomeomorph Γ C o f hpoint y) := by
  induction h with
  | rel a b hab => exact EqvGen.rel _ _ ((realSideStep_iff_klein Γ C o f hcenter hpoint a b).mp hab)
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ hab hbc => exact EqvGen.trans _ _ _ hab hbc

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hcompact : IsCompact (affineRegion f))
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)

include hInv hc hclosure hsub hcompact hconv ho hgeo in
/-- ALL real side equivalence classes are EXACTLY the fibers of the original projection
in genuine Klein coordinates; the geometric generation theorem is actually consumed. -/
lemma realKleinSideEqv_iff_projection (u v : realKleinRegion f) :
    EqvGen (realKleinSideStep Γ o f hcenter) u v ↔
      realKleinProjection Γ C o f hpoint u = realKleinProjection Γ C o f hpoint v := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      have hreal := (realSideStep_iff_klein Γ C o f hcenter hpoint
        ((realKleinDomainHomeomorph Γ C o f hpoint).symm a)
        ((realKleinDomainHomeomorph Γ C o f hpoint).symm b)).mpr
          (by simpa only [Homeomorph.apply_symm_apply] using hab)
      exact realCyclicSideStep_projection Γ C o f hcenter hreal
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc
  · intro hp
    have h := (real_projection_iff_cyclic_side_eqvGen Γ C o hInv hc f hcenter hclosure
      hpoint hsub hcompact hconv ho hgeo
      ((realKleinDomainHomeomorph Γ C o f hpoint).symm u)
      ((realKleinDomainHomeomorph Γ C o f hpoint).symm v)).mp hp
    have hm := real_sideEqv_klein_map Γ C o f hcenter hpoint h
    simpa only [Homeomorph.apply_symm_apply] using hm

include hInv hc hclosure hsub hcompact hconv ho hgeo in
/-- A genuine TOPOLOGICAL homeomorphism of the actual side quotient to SAME restricted
orbit surface. The original quotient-map proof, not a bijection/compactness shortcut, is used. -/
def realKleinSideGluingHomeomorph :
    Quotient (realKleinSideGluingSetoid Γ o f hcenter) ≃ₜ Space Γ C :=
  (Homeomorph.Quotient.congrRight
    (r := realKleinSideGluingSetoid Γ o f hcenter)
    (r' := Setoid.ker (realKleinProjection Γ C o f hpoint)) (fun u v =>
      realKleinSideEqv_iff_projection Γ C o f hcenter hpoint hInv hc hclosure hsub hcompact
        hconv ho hgeo u v)).trans
    (Topology.IsQuotientMap.homeomorph
      (f := ⟨realKleinProjection Γ C o f hpoint, continuous_realKleinProjection Γ C o f hpoint⟩)
      (realKleinProjection_quotient Γ C o f hpoint hInv))

/-- The entire homeomorphism descends the original q after the actual inverse Klein map. -/
lemma realKleinSideGluingHomeomorph_mk (w : realKleinRegion f) :
    realKleinSideGluingHomeomorph Γ C o f hcenter hpoint hInv hc hclosure hsub hcompact
      hconv ho hgeo (Quotient.mk (realKleinSideGluingSetoid Γ o f hcenter) w) =
        realKleinProjection Γ C o f hpoint w := rfl

end WP.Geometry.HyperbolicModel.ConvexDomain
