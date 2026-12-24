import Papers.WP.Proof.Geometry.ActualReflectionEvenSLFree
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open PrimitiveAxisBridge Axial.PrimitiveRoots WP.External.HyperbolicPacking

/-- An actual even matrix carrying just one closed-C point into C
 is an original stabilizer matrix. -/
lemma even_element_mem_old (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (η : wallEvenSL Γ C o ho)
    (x : ℍ) (hx : x ∈ C) (hηx : (η : SL(2, ℝ)) • x ∈ C) : (η : SL(2, ℝ)) ∈ Γ := by
  have hηx' : Matrix.SpecialLinearGroup.mapGL ℝ (η : SL(2, ℝ)) • x ∈ C := by
    simpa only [MulAction.compHom_smul_def] using! hηx
  obtain ⟨γ, he⟩ := wallGenerated_even_overlap Γ C hi hc hconv hgeo o ho
    (Matrix.SpecialLinearGroup.mapGL ℝ (η : SL(2, ℝ))) η.property
    (Matrix.SpecialLinearGroup.det_mapGL _) x hx hηx'
  have hval : (η : SL(2, ℝ)) = (γ : SL(2, ℝ)) := Matrix.SpecialLinearGroup.mapGL_injective he
  exact hval.symm ▸ γ.property

/-- ALL original raw primitive axes, including physical boundary axes, are promoted with the
 SAME axis and period. Every putative new proper root is forced into the old group by closed C. -/
def promoteClosedCutAxis (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (u : PrimitiveAxis (DeckGroup Γ) univ) :
    PrimitiveAxis (DeckGroup (wallEvenSL Γ C o ho)) univ := by
  let E := wallEvenSL Γ C o ho
  letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let γ : Γ := (deckEquiv Γ).symm u.deck
  let γE : E := wallEvenSLInclusion Γ C o ho γ
  have hu : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have ht (t : ℝ) : (γE : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [hu, deckEquiv_apply] using! u.translates t
  have haxis := primitiveAxis_range_subset Γ C hi hc hconv ⟨o, interior_subset ho⟩ u
  refine { deck := deckEquiv E γE
           axis := u.axis
           isometry := u.isometry
           period := u.period
           period_pos := u.period_pos
           translates := fun t => by rw [deckEquiv_apply]; exact ht t
           in_domain := fun _ => mem_univ _
           primitive := ?_ }
  intro δ m hm he
  let η : E := (deckEquiv E).symm δ
  have hroot : η ^ m = γE := by
    simpa only [map_pow, MulEquiv.symm_apply_apply] using congrArg (deckEquiv E).symm he
  have hcomm : Commute η γE := by rw [← hroot]; exact Commute.self_pow η m
  obtain ⟨s, hs⟩ := exists_shift_of_commute E γE η u.axis u.isometry u.period u.period_pos ht hcomm
  have hηC : (η : SL(2, ℝ)) • u.axis 0 ∈ C := by rw [hs]; exact haxis (mem_range_self _)
  have hη := even_element_mem_old Γ C hi hc hconv hgeo o ho η (u.axis 0)
    (haxis (mem_range_self 0)) hηC
  let ηΓ : Γ := ⟨η, hη⟩
  apply u.primitive (deckEquiv Γ ηΓ) m hm
  rw [← map_pow, hu]
  apply congrArg (deckEquiv Γ)
  apply Subtype.ext
  exact congrArg (fun d : E => (d : SL(2, ℝ))) hroot

/-- Every geometric/deck field retains the original true data, not a replacement primitive model. -/
theorem promoteClosedCutAxis_data (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (u : PrimitiveAxis (DeckGroup Γ) univ) :
    let E := wallEvenSL Γ C o ho
    let v := promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u
    v.axis = u.axis ∧ v.period = u.period ∧
      v.deck = @deckEquiv E (wallEvenSL_free Γ C hi hc hconv hgeo o ho)
        (wallEvenSLInclusion Γ C o ho ((deckEquiv Γ).symm u.deck)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- True primitive-element preservation for every original primitive hyperbolic matrix. -/
theorem even_inclusion_primitive_element (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hh : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hp : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ) :
    ∀ η : wallEvenSL Γ C o ho, ∀ n : ℕ, 2 ≤ n →
      η ^ n ≠ wallEvenSLInclusion Γ C o ho γ := by
  let E := wallEvenSL Γ C o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let u := primitiveAxis Γ γ hh hp
  let v := promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u
  intro η n hn he
  apply v.primitive (deckEquiv E η) n hn
  rw [← map_pow, he]
  have hd := (promoteClosedCutAxis_data Γ C hi hc hconv hgeo o ho u).2.2
  simpa only [v, u, primitiveAxis, MulEquiv.symm_apply_apply] using! hd.symm

end WP.Geometry.HyperbolicModel.ConvexDomain
