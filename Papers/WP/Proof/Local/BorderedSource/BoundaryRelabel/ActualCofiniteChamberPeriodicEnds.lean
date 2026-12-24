import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofiniteChamberMixedRetention
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberFrontierWall

/-! Actual arclength on each retained wall gives the positive mixed
end conditions on the same principal chamber after retwisting. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift

variable {R Γ Λ : CofiniteSurfaceGroup} {n m : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (A : Fin m → PSLAxis Γ.val) (B : Fin m → PSLAxis Λ.val)
  (v : Vertex Γ.val A) (w : Vertex Λ.val B)
  (rho : BorderedWP.MarkedRepresentation P L)
  (hGroup : rho.val.hom.range = Deck (componentSurface Γ.val A v))
  (E : Deck Γ.val ≃* Deck Λ.val)

local notation "emb" => actualCoarseChamberDeckEmbedding A v rho hGroup
local notation "sig" => transportedCoarseChamberRepresentation A v rho hGroup E

/-- The actual original mixed representation retains its exact
admissibility after an arclength-preserving physical retwist on the
cofinite parent which matches the actual parabolic classes. -/
theorem original_mixed_cofinite_chamber_retains_admissibility
    (hA : IsSimpleCut Γ.val A) (hB : IsSimpleCut Λ.val B)
    (hStab : (componentStabilizer Γ.val A v).map E.toMonoidHom = componentStabilizer Λ.val B w)
    (H : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H)
    (hAct : ∀ d : Deck Γ.val, ∀ z : ℍ, H ((d : PSL2) • z) = (E d : PSL2) • H z)
    (hC : H '' componentRegion Γ.val A v = componentRegion Λ.val B w)
    (hCusp : ∀ d : Deck Γ.val, IsParabolicPSL (d : PSL2) ↔ IsParabolicPSL (E d : PSL2))
    (hArc : ∀ i : Fin m, ∀ x y : ℍ, x ∈ range (A i).axis → y ∈ range (A i).axis →
      dist (H x) (H y) = dist x y) :
    BorderedWP.MixedAdmissible P L sig := by
  apply original_mixed_retains_admissibility_under_cofinite_chamber_transport A B v w rho hGroup E
    hA hB hStab H hH hAct hC hCusp
  intro i hi
  let p := P.generator i
  obtain ⟨a,hA',t,ht,hMove⟩ := rho.property.boundary_axial i hi
  have hSet : axisSet (rho.val.hom p) = range a :=
    axisSet_eq_range _ _ hA' _ ht hMove
  have hOldCore : CoreCover.coreDomain rho.val.hom.range = closure (componentRegion Γ.val A v) := by
    rw [hGroup]
    exact (Classical.finite_area_cut_core Γ.val A hA v Γ.property
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)).1
  have hCuff : range a ⊆ frontier (closure (componentRegion Γ.val A v)) := by
    rw [←hOldCore,←hSet]
    exact rho.property.boundary_frontier i hi
  obtain ⟨W,hW⟩ := original_frontier_geodesic_contained_in_one_lifted_wall Γ.val A hA v a hA'.continuous hCuff
  obtain ⟨j,d,hD⟩ := W.property
  let b := H ∘ a
  have hb : Isometry b := by
    apply Isometry.of_dist_eq
    intro r s
    obtain ⟨x,hx,hr⟩ := hD.symm ▸ hW (mem_range_self r)
    obtain ⟨y,hy,hs⟩ := hD.symm ▸ hW (mem_range_self s)
    change dist (H (a r)) (H (a s)) = dist r s
    have hr' : (d : PSL2) • x = a r := hr
    have hs' : (d : PSL2) • y = a s := hs
    calc
      dist (H (a r)) (H (a s)) = dist (H x) (H y) := by
        rw [←hr',←hs',hAct,hAct,(isometry_smul ℍ (E d : PSL2)).dist_eq]
      _ = dist x y := hArc j x y hx hy
      _ = dist ((d : PSL2) • x) ((d : PSL2) • y) :=
        ((isometry_smul ℍ (d : PSL2)).dist_eq x y).symm
      _ = dist r s := by rw [hr',hs',hA'.dist_eq]
  have hBStep (s : ℝ) : ((sig).hom p) • b s = b (s+t) := by
    change (E (emb p) : PSL2) • H (a s) = H (a (s+t))
    rw [←hAct]
    exact congrArg H (hMove s)
  have hNew : axisSet ((sig).hom p) = range b :=
    axisSet_eq_range _ _ hb _ ht hBStep
  refine ⟨⟨b,hb,t,ht,hBStep⟩,?_,?_⟩
  · exact (psl_period_eq_translationLength _ b hb t ht hBStep).symm.trans
      ((psl_period_eq_translationLength _ a hA' t ht hMove).trans (rho.property.boundary_length i hi))
  · change H '' axisSet (rho.val.hom p) = axisSet ((sig).hom p)
    rw [hSet,hNew,←range_comp]

#print axioms original_mixed_cofinite_chamber_retains_admissibility

end WP.V5.BoundaryRelabelProposal
