import Papers.WP.Proof.Geometry.CompactConvexFundamentalDomain
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

/-- Linear coordinates retain the actual maximum norm on the CW parameter plane. -/
def fundamentalCoordinates : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

def fundamentalPlaneChart : ℍ → (Fin 2 → ℝ) := fundamentalCoordinates ∘ klein

lemma fundamentalPlaneChart_openEmbedding : IsOpenEmbedding fundamentalPlaneChart := by
  have hk : IsOpenEmbedding klein := by
    change IsOpenEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenEmbedding_subtypeVal.comp kleinHomeomorph.isOpenEmbedding
  exact fundamentalCoordinates.toHomeomorph.isOpenEmbedding.comp hk

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- A genuine closed disk on the same compact fundamental domain, with exact interior
and sphere predicates on the actual subtype points. No Jordan or characteristic map is input. -/
theorem exists_fundamental_disk_homeomorph (hInv : Invariant Γ C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hQ : IsCompact (imageDomain Γ C)) :
    ∃ e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o,
      (∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1) ∧
      (∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1) := by
  let K := fundamentalDomain Γ C o
  let κ := fundamentalPlaneChart
  let S : Set (Fin 2 → ℝ) := κ '' K
  have hκ := fundamentalPlaneChart_openEmbedding
  have hK := fundamentalDomain_compact Γ C o hInv hQ
  have hS : IsCompact S := hK.image hκ.continuous
  have hconvS : Convex ℝ S := by
    have heS : fundamentalCoordinates '' (klein '' K) = S := by
      ext x
      constructor
      · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨klein z, ⟨z, hz, rfl⟩, rfl⟩
    rw [← heS]
    exact (fundamentalDomain_klein_convex Γ C o hconv).linear_image
      fundamentalCoordinates.toLinearMap
  have hoK := center_interior_fundamentalDomain Γ C o ho
  have hInt : κ ⁻¹' interior S = interior K := by
    rw [hκ.isOpenMap.preimage_interior_eq_interior_preimage hκ.continuous]
    exact congrArg interior (Set.preimage_image_eq _ hκ.injective)
  have hFront : κ ⁻¹' frontier S = frontier K := by
    rw [hκ.isOpenMap.preimage_frontier_eq_frontier_preimage hκ.continuous]
    exact congrArg frontier (Set.preimage_image_eq _ hκ.injective)
  have hne : (interior S).Nonempty := by
    refine ⟨κ o, ?_⟩
    change o ∈ κ ⁻¹' interior S
    rwa [hInt]
  obtain ⟨h, hI, hCl, hF⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconvS hne hS.isBounded
  have hClosed : h '' S = closedBall 0 1 := by
    simpa only [hS.isClosed.closure_eq] using hCl
  let eK : K ≃ₜ S := hκ.toIsEmbedding.homeomorphImage K
  let eS : S ≃ₜ closedBall (0 : Fin 2 → ℝ) 1 :=
    (h.isEmbedding.homeomorphImage S).trans (Homeomorph.setCongr hClosed)
  let e := eS.symm.trans eK.symm
  have he (x : closedBall (0 : Fin 2 → ℝ) 1) : κ (e x) = h.symm x.val := by
    change κ (eK.symm (eS.symm x)) = h.symm x.val
    have heK := congrArg Subtype.val (eK.apply_symm_apply (eS.symm x))
    change κ (eK.symm (eS.symm x)) = (eS.symm x).val at heK
    have heS : h (eS.symm x).val = x.val :=
      congrArg Subtype.val (eS.apply_symm_apply x)
    have hx : (eS.symm x).val = h.symm x.val := by
      apply h.injective
      exact heS.trans (h.apply_symm_apply x.val).symm
    exact heK.trans hx
  refine ⟨e, ?_, ?_⟩
  · intro x
    change (e x).val ∈ interior K ↔ x.val ∈ ball 0 1
    rw [← hInt]
    change κ (e x) ∈ interior S ↔ x.val ∈ ball 0 1
    rw [he, ← hI, h.image_eq_preimage_symm]
    rfl
  · intro x
    change (e x).val ∈ frontier K ↔ x.val ∈ sphere 0 1
    rw [← hFront]
    change κ (e x) ∈ frontier S ↔ x.val ∈ sphere 0 1
    rw [he, ← hF, h.image_eq_preimage_symm]
    rfl

end WP.Geometry.HyperbolicModel.ConvexDomain
