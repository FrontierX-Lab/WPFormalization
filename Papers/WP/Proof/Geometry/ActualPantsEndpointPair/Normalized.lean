import Papers.WP.Proof.Geometry.ActualPantsEndpointPair.Algebra

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsEndpointPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.PantsWaistAnchor
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.QuotientConjugacyProof

/-- ONE upper budget before every actual group/frame: a normalized
physical waist endpoint gives two actual axial primitive generators of the
COMPLETE same group at that endpoint. All identities and upper bounds are
proved from the original matrices, not supplied as model-result fields. -/
theorem uniform_normalized_endpoint_pair (d S:ℝ) (hd:0<d) :
    ∃K:ℝ,0<K ∧ ∀s∈Icc d S,∀hs:0<s,∀(H:Subgroup PSL2)(C:PSL2),
      H.map (MulAut.conj C).toMonoidHom=(sourceParabolicAtWaist s hs).val.group→
      ∀p:ℍ,C • p∈range (waistAxis s hs)→
      ∃g2 g3:PSL2,Subgroup.closure ({g2,g3}:Set PSL2)=H ∧
        ∀g∈({g2,g3}:Set PSL2),IsPrimitiveIn H g ∧ IsAxial g ∧ dist p (g • p)≤K := by
  obtain ⟨K,hK,hBudget⟩:=actual_waist_endpoint_generating_budget d S hd
  refine ⟨K,hK,?_⟩
  intro s hs hspos H C hC p hp
  obtain ⟨δ,_hδG,hδ⟩:=hBudget s hs hspos (C • p) hp
  let w:=2*Real.cosh (s/4)
  let u (n:ℕ):PSL2:=QuotientGroup.mk ((δ:SL(2,ℝ))⁻¹*generatingWord w n*δ)
  let g (n:ℕ):PSL2:=C⁻¹*u n*C
  have hBack:(sourceParabolicAtWaist s hspos).val.group.map (MulAut.conj C⁻¹).toMonoidHom=H:=
    conjugate_group_back H _ C hC
  have hGroup:Subgroup.closure ({g 2,g 3}:Set PSL2)=H := by
    have him:({g 2,g 3}:Set PSL2)=(MulAut.conj C⁻¹).toMonoidHom '' ({u 2,u 3}:Set PSL2) := by
      rw [image_pair]
      change {C⁻¹*u 2*C,C⁻¹*u 3*C}={C⁻¹*u 2*(C⁻¹)⁻¹,C⁻¹*u 3*(C⁻¹)⁻¹}
      rw [inv_inv]
    rw [him,←MonoidHom.map_closure]
    have hu:Subgroup.closure ({u 2,u 3}:Set PSL2)=(sourceParabolicAtWaist s hspos).val.group:=
      actual_projected_pair_generates w δ
    rw [hu]
    exact hBack
  have hBoth (n:ℕ) (hn:n∈({2,3}:Set ℕ)):
      IsPrimitiveIn H (g n) ∧ IsAxial (g n) ∧ dist p (g n • p)≤K := by
    have hw:2<w:=source_waist_parameter_gt_two s hspos
    have hprim:=primitive_conjugate (sourceParabolicAtWaist s hspos).val.group C⁻¹ (u n)
      (actual_projected_pair_primitive w hw δ n)
    rw [hBack] at hprim
    have hAx:IsAxial (u n) := by
      have h0:IsAxial (QuotientGroup.mk (generatingWord w n):PSL2):=
        (isAxial_mk_iff _).mpr (generating_word_hyperbolic w hw n (by rcases hn with rfl|rfl <;> omega))
      have hh:=isAxial_conjugate (QuotientGroup.mk (δ:SL(2,ℝ)):PSL2)⁻¹ _ h0
      simpa only [u,QuotientGroup.mk_mul,QuotientGroup.mk_inv,inv_inv] using hh
    have hgAx:IsAxial (g n):=by simpa only [g,inv_inv] using isAxial_conjugate C⁻¹ (u n) hAx
    have hbd:dist p (g n • p)≤K := by
      have he:=conjugate_displacement_at C⁻¹ (u n) (C • p)
      simp only [inv_smul_smul,inv_inv] at he
      change dist p (g n • p)=_ at he
      rw [he]
      exact (hδ n hn).1
    exact ⟨by simpa only [g,inv_inv] using hprim,hgAx,hbd⟩
  refine ⟨g 2,g 3,hGroup,?_⟩
  intro a ha
  rcases ha with rfl|rfl
  · exact hBoth 2 (Or.inl rfl)
  · exact hBoth 3 (Or.inr rfl)

end WP.V5.Stage1.PantsEndpointPair
