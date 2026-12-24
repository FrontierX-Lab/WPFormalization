import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorGlue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySpecial
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationGenuineMarkLift
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension

/-! Marked points lift to special points on the normalized components. -/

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

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [LocallyOfFiniteType q]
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

variable {n : ℕ} (s : Fin n → Point X)

theorem special_mark (hs : ∀ i, s i ≫ q = 𝟙 _) (i : Fin n) :
    ∃ (j : Fin (m + 1)) (p : Point ((N) j)), p ∈ originalNormalizedSpecialPoints q e s j ∧
      p ≫ (ν j) = s i := by
  let _ : IsFinite (f₀) := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective (f₀) := actualGenericStalkNormalization_surjective q e
  obtain ⟨p,hp⟩ := actualFiniteSurjective_lift_fieldPoint (f₀) (s i)
  obtain ⟨j,v,rfl⟩ := factor_component q e p
  rw [Category.assoc,factor_projection] at hp
  exact ⟨j,v,⟨by rw [← Category.assoc,hp,hs],Or.inr ⟨i,hp⟩⟩,hp⟩

include hn in
omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
theorem plain_locus_iff (x : X) : x ∈ q.smoothLocus ↔ SmoothAt q x := by
  constructor
  · intro hx
    let V := q.smoothLocus
    let _ : Smooth (V.ι ≫ q) := smoothLocus_openRestriction_smooth _
    obtain ⟨U,d,hy,hU⟩ := actualSmooth_exists_fixedRelativeDimensionNeighbourhood
      (V.ι ≫ q) ⟨x,hx⟩
    let j := U.ι ≫ V.ι
    have hh : SmoothOfRelativeDimension d (j ≫ q) := by
      unfold j
      rw [Category.assoc]
      exact hU
    let z : ↥(U.toScheme) := ⟨⟨x,hx⟩,hy⟩
    have hz := irreducibleComponent_mem_irreducibleComponents z
    obtain ⟨_,v,hv,a,_,hc⟩ := actualNodal_componentGenericPoint_smoothAt (j ≫ q)
      (atWorstNodal_openImmersion _ j hn) hz
      (hz.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hz))
    have he := smoothRelativeDimension_eq_of_nonempty _ a d 1
      (HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d) v _ hh) hc
    exact ⟨_,j,inferInstance,z,rfl,he ▸ hh⟩
  rintro ⟨_,j,hj,z,hz,hs⟩
  let _ : Smooth (j ≫ q) := SmoothOfRelativeDimension.smooth 1 _
  rw [← hz]
  change z ∈ j ⁻¹ᵁ q.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
