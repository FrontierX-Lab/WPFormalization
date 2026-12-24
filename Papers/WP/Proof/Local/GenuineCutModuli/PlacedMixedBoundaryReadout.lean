import Papers.WP.Proof.Local.GenuineCutModuli.PlacedPrimitiveBoundaryLabels
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceTupleOrbit
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier

/-! When an actual marked child representation is placed in its
actual physical piece, distinct positive peripheral labels read
distinct intrinsic boundary components. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.V5.Spectral.MarkedTwoCuspProof (conjugate_axis_frontier)
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {x : Fin n → ℝ}
  (ρ : BorderedWP.MarkedRepresentation P x)
  (Γ : SurfaceGroup) (q : PSL2)
  (hQ : (BorderedWP.markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = Γ.val.group)

/-- The placed original marked holonomy is an equivalence onto the
actual target piece deck group. -/
def placedMarkedDeckEquiv : Deck R.val ≃* Deck Γ :=
  ((MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨fun _ _ h => ρ.property.faithful (congrArg Subtype.val h),fun ⟨_,a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩ :
      Deck R.val ≃* Deck (BorderedWP.markedImage ρ))).trans
    (conjugateDeckEquiv (BorderedWP.markedImage ρ) Γ q hQ)

theorem placedMarkedDeckEquiv_coe (b : Deck R.val) :
    (placedMarkedDeckEquiv ρ Γ q hQ b : PSL2) = q * ρ.val.hom b * q⁻¹ := by
  unfold placedMarkedDeckEquiv
  rw [MulEquiv.trans_apply,conjugateDeckEquiv_coe]
  rfl

variable (l : SL2Lift (Deck Γ)) [hDisc : DiscreteTopology l.group] [hFree : IsCancelSMul l.group ℍ] {k : ℕ}
  (B : BoundarySystem Γ k) (hGeo : LocallyGeodesicBoundary (CoreCover.coreDomain (Deck Γ)))

include l hDisc hFree hGeo in
/-- Every positive marked end has its actual boundary label in the
same chamber. The conjugating element lies in this piece group. -/
theorem exists_unique_placed_mixed_boundary_label (i : Fin n) (hi : 0 < x i) :
    ∃! j, pslConjugateOrInverse (placedMarkedDeckEquiv ρ Γ q hQ (P.generator i)) (B.axis j).deck := by
  let E := placedMarkedDeckEquiv ρ Γ q hQ
  let d := E (P.generator i)
  have hd : (d : PSL2) = q * ρ.val.hom (P.generator i) * q⁻¹ :=
    placedMarkedDeckEquiv_coe ρ Γ q hQ _
  have hAx : IsAxial (d : PSL2) := by
    rw [hd]
    obtain ⟨a,ha,p,hp,htr⟩ := ρ.property.boundary_axial i hi
    refine ⟨fun t => q • a t,(isometry_smul ℍ q).comp ha,p,hp,fun t => ?_⟩
    simp only [mul_smul,inv_smul_smul,htr]
  have hPrim : IsPrimitiveDeck Γ d := by
    refine ⟨fun e => (P.primitive i).1 (E.injective (e.trans E.map_one.symm)),fun g n hn he => ?_⟩
    apply (P.primitive i).2 (E.symm g) n hn
    exact E.injective (by rw [map_pow,E.apply_symm_apply]; exact he)
  have hFront : axisSet (d : PSL2) ⊆ frontier (CoreCover.coreDomain (Deck Γ)) := by
    rw [hd]
    exact conjugate_axis_frontier (BorderedWP.markedImage ρ) Γ q (ρ.val.hom (P.generator i))
      hQ (ρ.property.boundary_frontier i hi)
  exact exists_unique_native_primitive_boundary_label Γ l B hGeo d hAx hPrim hFront

/-- The physical boundary label of a placed original positive end is
injective on the original individually named slots. -/
theorem placed_mixed_boundary_label_injective {i j : Fin n} {c : Fin k}
    (hi : pslConjugateOrInverse (placedMarkedDeckEquiv ρ Γ q hQ (P.generator i)) (B.axis c).deck)
    (hj : pslConjugateOrInverse (placedMarkedDeckEquiv ρ Γ q hQ (P.generator j)) (B.axis c).deck) :
    i = j := by
  let E := placedMarkedDeckEquiv ρ Γ q hQ
  by_contra h
  apply P.distinct i j h
  obtain ⟨b,hb | hb⟩ := pslConjugate_trans hi (pslConjugate_symm hj)
  · refine ⟨E.symm b,Or.inl ?_⟩
    apply E.injective
    rw [map_mul,map_mul,map_inv,E.apply_symm_apply]
    exact hb
  · refine ⟨E.symm b,Or.inr ?_⟩
    apply E.injective
    rw [map_mul,map_mul,map_inv,map_inv,E.apply_symm_apply]
    exact hb

end WP.V5.GenuineChildCut
