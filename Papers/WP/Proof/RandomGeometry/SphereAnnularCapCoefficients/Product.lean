import Papers.WP.Proof.RandomGeometry.SphereAnnularCapCoefficients.Boundary

/-! Exact actual two-cap physical volume product in the original EGF
normalization. Every original cusp is counted once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
universe u v
namespace WP.V5.Stage1.SphereAnnular
open WP.External WP.V5.Stage1.SphereEdge WP.V5.Stage1.BoundaryGraph
variable {n:ℕ}

theorem cap_complement_card (S:Finset (Fin n)):
    (Finset.univ\S).card=n-S.card:=by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin]

theorem cap_card_sum (S:Finset (Fin n)):
    S.card+(Finset.univ\S).card=n:=by
  have hm:S.card≤n:=by simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ S)
  rw [cap_complement_card]
  omega

variable {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)

/-- Complete actual WP volume factors, original factorials and original
P-exponent. Both stable caps are physical components of the SAME cut. -/
theorem cap_volumeProduct_coefficient (S:StableCaps n)(x:Fin 1→ℝ)(hx:∀i,0≤x i):
    (capCut S.val).volumeProduct G x=
      (2*Real.pi^2)^(n-4)*(S.val.card.factorial:ℝ)*((Finset.univ\S.val).card.factorial:ℝ)*
        boundaryCoefficient P G 0 1 x S.val.card*
        boundaryCoefficient P G 0 1 x (Finset.univ\S.val).card:=by
  have h0:=cap_volume_coefficient G S 0 x hx
  have h1:=cap_volume_coefficient G S 1 x hx
  rw [capCut_cusps_zero] at h0
  rw [capCut_cusps_one] at h1
  have hc:=cap_card_sum S.val
  have hd:WP.dimension 0 (1+S.val.card)+WP.dimension 0 (1+(Finset.univ\S.val).card)=n-4:=by
    have hS:=S.property
    dsimp only [WP.dimension]
    omega
  unfold MulticurveCutData.volumeProduct
  rw [Fin.prod_univ_two]
  change wpVolume G 0 _ _*wpVolume G 0 _ _=_
  rw [h0,h1]
  calc
    _=((2*Real.pi^2)^WP.dimension 0 (1+S.val.card)*
        (2*Real.pi^2)^WP.dimension 0 (1+(Finset.univ\S.val).card))*
        (S.val.card.factorial:ℝ)*((Finset.univ\S.val).card.factorial:ℝ)*
        boundaryCoefficient P G 0 1 x S.val.card*
        boundaryCoefficient P G 0 1 x (Finset.univ\S.val).card:=by ring
    _=_:=by rw [←pow_add,hd]

end WP.V5.Stage1.SphereAnnular
