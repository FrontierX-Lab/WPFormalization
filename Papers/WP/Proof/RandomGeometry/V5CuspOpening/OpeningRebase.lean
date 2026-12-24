import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! Transport a mixed-end marked surface along a geometrically realized
deck isomorphism preserving each positive peripheral class. The effective
image, including its complete quotient and its core, is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels WP.V5.Local.MarkedReference
open WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking WP.V5.Local.FullWordCut

set_option maxHeartbeats 1000000 in
-- The two reference groups require separate checks of the full mixed admissibility data.
/-- This comparison allows the reference deck groups to differ. -/
theorem rebase_mixed_opening {R T : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Q : PeripheralSystem T.val n) (σ : Equiv.Perm (Fin n))
    (E : Deck R.val ≃* Deck T.val) (ρ : FN.MarkedRepresentation P)
    (hρ : ∀ a, ρ.val.hom a = (E a : PSL2))
    (hE : ∀ i, IsConj (E (P.generator i)) (Q.generator (σ i)))
    {L : Fin n → ℝ} (η : BorderedWP.MarkedRepresentation Q L)
    (hLσ : ∀ i, L (σ i) = L i) :
    ∃ ν : BorderedWP.MarkedRepresentation P L,
      (∀ a, ν.val.hom a = η.val.hom (E a)) ∧ markedImage ν = markedImage η := by
  let f : Representation R := ⟨η.val.hom.comp E.toMonoidHom⟩
  have hRange : f.hom.range = η.val.hom.range := by
    change (η.val.hom.comp E.toMonoidHom).range = _
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr E.surjective,Subgroup.map_top]
  have hD : DiscreteTopology f.hom.range := hRange.symm ▸ η.property.discrete
  have hT : WP.V5.Local.TorsionFree f.hom.range := hRange.symm ▸ η.property.torsionFree
  have hI : representationImage R f hD hT = markedImage η := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.toSubgroup_injective
    exact hRange
  have hC (i : Fin n) : ∃ c : Deck T.val,
      E (P.generator i) = c * Q.generator (σ i) * c⁻¹ := by
    obtain ⟨c,hc⟩ := isConj_iff.mp (hE i).symm
    exact ⟨c,hc.symm⟩
  have hIm (i : Fin n) :
      pslConjugateOrInverse
        (⟨η.val.hom (Q.generator (σ i)),⟨_,rfl⟩⟩ : Deck (markedImage η))
        ⟨η.val.hom (E (P.generator i)),⟨_,rfl⟩⟩ := by
    obtain ⟨b,hb⟩ := hC i
    refine ⟨⟨η.val.hom b,⟨b,rfl⟩⟩,Or.inl (Subtype.ext ?_)⟩
    change η.val.hom (E (P.generator i)) =
      η.val.hom b * η.val.hom (Q.generator (σ i)) * (η.val.hom b)⁻¹
    rw [hb,map_mul,map_mul,map_inv]
  refine ⟨⟨f,⟨η.property.nonnegative,η.property.faithful.comp E.injective,hD,hT,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩,fun _ => rfl,hI⟩
  · obtain ⟨u,hu,heu⟩ := ρ.property.marking
    obtain ⟨v,hv,hev⟩ := η.property.marking
    refine ⟨u.trans v,plane_isotopicToIdentity_composition hu hv,?_⟩
    intro a z
    change v (u ((a : PSL2) • z)) = η.val.hom (E a) • v (u z)
    rw [heu,hρ,hev]
  · intro a
    change IsParabolicPSL (η.val.hom (E a)) ↔ _
    rw [η.property.cusps]
    have hPower (i : Fin n) :
        PowerClass (Q.generator (σ i)) (E a) ↔ PowerClass (P.generator i) a := by
      obtain ⟨b,hb⟩ := hC i
      rw [← powerClass_equiv E (P.generator i) a,hb,powerClass_conjugate]
    constructor
    · rintro ⟨i,c,m,hL,hm,ha⟩
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [hLσ] at hL
      obtain ⟨b,k,hk,hb⟩ := (hPower j).mp ⟨c,m,hm,ha⟩
      exact ⟨j,b,k,hL,hk,hb⟩
    · rintro ⟨i,c,m,hL,hm,ha⟩
      obtain ⟨b,k,hk,hb⟩ := (hPower i).mpr ⟨c,m,hm,ha⟩
      exact ⟨σ i,b,k,(hLσ i).trans hL,hk,hb⟩
  · intro i hi
    have hBack : pslConjugateOrInverse
        (⟨η.val.hom (E (P.generator i)),⟨_,rfl⟩⟩ : Deck (markedImage η))
        ⟨η.val.hom (Q.generator (σ i)),⟨_,rfl⟩⟩ := by
      obtain ⟨b,hb | hb⟩ := hIm i
      · exact ⟨b⁻¹,Or.inl (by rw [hb]; group)⟩
      · exact ⟨b⁻¹,Or.inr (by rw [hb]; group)⟩
    exact axial_of_conjugateOrInverse _ _ hBack
      (η.property.boundary_axial (σ i) (by rwa [hLσ]))
  · intro i hi
    exact (physicalLength_of_conjugateOrInverse _ _ _ (hIm i)).trans
      (η.property.boundary_length (σ i) (by rwa [hLσ]) |>.trans (hLσ i))
  · intro i hi
    obtain ⟨b,hb⟩ := hC i
    let δ : Deck (markedImage η) := ⟨η.val.hom b,⟨b,rfl⟩⟩
    change axisSet (η.val.hom (E (P.generator i))) ⊆ _
    rw [hRange]
    have hAxis : axisSet (η.val.hom (E (P.generator i))) =
        (Homeomorph.smul (δ : PSL2)) '' axisSet (η.val.hom (Q.generator (σ i))) := by
      rw [hb,map_mul,map_mul,map_inv,axisSet_conjugate]
      rfl
    have hCore : (Homeomorph.smul (δ : PSL2)) ''
        frontier (CoreCover.coreDomain η.val.hom.range) =
        frontier (CoreCover.coreDomain η.val.hom.range) := by
      rw [Homeomorph.image_frontier]
      exact congrArg frontier (coreDomain_smul (markedImage η) δ)
    rw [hAxis]
    exact (image_mono (η.property.boundary_frontier (σ i)
      (by rwa [hLσ]))).trans_eq hCore
  · rw [hRange]
    exact η.property.core_interior_nonempty
  · rw [hI]
    exact η.property.core_finite

end WP.V5.CuspOpening
