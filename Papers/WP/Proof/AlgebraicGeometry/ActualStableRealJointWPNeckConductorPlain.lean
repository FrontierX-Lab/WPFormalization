import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorSpecial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyNormalize

/-! The normalized component and its lift are unique above every smooth point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale

namespace Surface
namespace Realizable

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}}

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [IsProper q]
  (hn : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent X)

local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "f₀" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap X)
local notation "Z₀" => Scheme.Hom.normalization (actualGenericStalkCoproductMap X)
local notation "g₀" => actualNodalSingularι q
local notation "Σ₀" => actualNodalSingularScheme q
local notation "Ξ₀" => actualNodalNormalizedConductor q

open Filter _root_.Topology Brody
local notation "o" => IsLocalRing.closedPoint ℂ

include q e in
theorem normalized_point (x : Point X) :
    ∃ (j : Fin (m + 1)) (p : Point ((N) j)), p ≫ (ν j) = x := by
  let _ : IsFinite (f₀) := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective (f₀) := actualGenericStalkNormalization_surjective q e
  obtain ⟨p,hp⟩ := actualFiniteSurjective_lift_fieldPoint (f₀) x
  obtain ⟨j,v,rfl⟩ := factor_component q e p
  rw [Category.assoc,factor_projection] at hp
  exact ⟨j,v,hp⟩

include hn in
theorem normalized_eq {j k : Fin (m + 1)} (p : Point ((N) j)) (r : Point ((N) k))
    (hp : (p ≫ (ν j)) (o) ∈ q.smoothLocus) (he : p ≫ (ν j) = r ≫ (ν k)) :
    p ≫ actualNormalizationComponentι q e j = r ≫ actualNormalizationComponentι q e k := by
  obtain ⟨R,hR,i,hi,w,hw,hf⟩ := actualGenericStalkNormalization_smoothAffine_isIso q
    ((plain_locus_iff q hn _).mp hp)
  obtain ⟨u,hu⟩ := lift_at i _ ⟨w,hw⟩
  refine (Brody.lift_iso (f₀) i _ u ?_).trans (Brody.lift_iso (f₀) i _ u ?_).symm
  · rw [Category.assoc,factor_projection,hu]
  · rw [Category.assoc,factor_projection,hu,he]

include hn in
theorem normalized_index {j k : Fin (m + 1)} (p : Point ((N) j)) (r : Point ((N) k))
    (hp : (p ≫ (ν j)) (o) ∈ q.smoothLocus) (he : p ≫ (ν j) = r ≫ (ν k)) : j = k := by
  by_contra h
  have hd := actualNormalizationComponentι_pairwise_disjoint q e h
  have hh := normalized_eq q hn e p r hp he
  have hx : (r ≫ actualNormalizationComponentι q e k) (o) ∈
      (actualNormalizationComponentι q e j).opensRange := by
    rw [← hh]
    exact ⟨_,rfl⟩
  exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr hd) hx ⟨_,rfl⟩

include hn in
theorem normalized_inj {j : Fin (m + 1)} (p r : Point ((N) j))
    (hp : (p ≫ (ν j)) (o) ∈ q.smoothLocus) (he : p ≫ (ν j) = r ≫ (ν j)) : p = r :=
  (cancel_mono _).mp (normalized_eq q hn e p r hp he)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
