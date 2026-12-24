import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! Identify the punctures exactly on each normalized component. -/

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

variable {n : ℕ} (s : Fin n → Point X)
local notation "o" => IsLocalRing.closedPoint ℂ

include hn in
theorem special_iff (j : Fin (m + 1)) (p : Point ((N) j)) (hp : p ≫ (ν j) ≫ q = 𝟙 _) :
    p ∈ originalNormalizedSpecialPoints q e s j ↔
      ¬ ((p ≫ (ν j)) (o) ∈ q.smoothLocus ∧ ∀ i, p ≫ (ν j) ≠ s i) := by
  constructor
  · rintro h ⟨hx,ho⟩
    exact Brody.special_excluded q e s j p ((plain_locus_iff q hn _).mp hx) ho h
  intro h
  refine ⟨hp,?_⟩
  by_cases he : ∃ i, p ≫ (ν j) = s i
  · exact Or.inr he
  have hs : ¬ SmoothAt q ((p ≫ (ν j)) (o)) :=
    fun hx => h ⟨(plain_locus_iff q hn _).mpr hx,fun i hi => he ⟨i,hi⟩⟩
  have hr : Set.range (p ≫ (ν j)) ⊆ Set.range (g₀) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (o),actualNodalSingularι_range]
    exact hs
  let _ : IsClosedImmersion (p ≫ (ν j)) :=
    isClosedImmersion_of_comp_eq_id q _ (by rw [Category.assoc,hp])
  obtain ⟨u,hu⟩ := reducedClosedImmersion_exists_lift_of_range_subset _ _ hr
  have hv : (p ≫ actualNormalizationComponentι q e j) ≫ (f₀) = u ≫ (g₀) := by
    rw [Category.assoc,factor_projection,hu]
  refine Or.inl ⟨pullback.lift _ _ hv,?_⟩
  rw [pullback.lift_fst_assoc]
  unfold actualNormalizationComponentι
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
