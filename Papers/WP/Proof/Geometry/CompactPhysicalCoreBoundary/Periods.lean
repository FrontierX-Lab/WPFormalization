import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CompactCoreBoundary
open Set Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Axial.Periods Axial.PrimitiveRoots PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
/-- Only the actual physical boundary is compact; the core may have cusps. -/
theorem boundaryLineTrace_compact_of_boundaryCompact (C : Set ℍ)
    (hInv : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsCompact (boundaryLineTrace Γ C hInv hc P) := by
  let : CompactSpace (boundary Γ C) := isCompact_iff_compactSpace.mp hB
  exact (boundaryLineTrace_isClopen Γ C hInv hc hgeo P hP).isClosed.isCompact

/-- Compactness of the true component supplies a nonzero period; it is not an input. -/
theorem boundary_axis_positive_shift_of_boundaryCompact (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ r > 0, r ∈ shifts Γ (conjugateAxis P) := by
  by_contra h
  push Not at h
  have hzero (r : ℝ) (hr : r ∈ shifts Γ (conjugateAxis P)) : r = 0 := by
    have hle : r ≤ 0 := le_of_not_gt (fun hp => h r hp hr)
    have hge : 0 ≤ r := by
      by_contra hn
      exact h (-r) (neg_pos.mpr (lt_of_not_ge hn)) ((shifts Γ _).neg_mem hr)
    exact le_antisymm hle hge
  have hi : Function.Injective (boundaryComponentParam Γ C hInv hc P hP) := by
    intro s t he
    have hp := congrArg (fun z : boundaryLineTrace Γ C hInv hc P => z.val.val.val) he
    have hs := hzero _ ((boundary_axis_fiber Γ C hInv hgeo P hP s t).mp hp)
    linarith only [hs]
  have hm := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(boundaryComponentParam_openQuotient Γ C hInv hc hgeo P hP).isQuotientMap, hi⟩
  let e := hm.homeomorph (boundaryComponentParam Γ C hInv hc P hP)
  have := isCompact_iff_compactSpace.mp (boundaryLineTrace_compact_of_boundaryCompact Γ C hInv hc hgeo hB P hP)
  have hcompact : IsCompact (univ : Set ℝ) := by
    simpa using isCompact_univ.image e.symm.continuous
  have hbounded := hcompact.isBounded
  exact NormedSpace.unbounded_univ ℝ ℝ hbounded


variable [DiscreteTopology Γ]

/-- The complete boundary stabilizer, with its actual least positive primitive generator. -/
theorem boundary_axis_generator_of_boundaryCompact (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ (q : ℝ) (γ : Γ),
      IsLeast {r : ℝ | r ∈ shifts Γ (conjugateAxis P) ∧ 0 < r} q ∧
      shifts Γ (conjugateAxis P) = AddSubgroup.zmultiples q ∧
      (∀ t, (γ : SL(2, ℝ)) • conjugateAxis P t = conjugateAxis P (t + q)) ∧
      (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) ∧
      (∀ η : Γ, (∀ t, (η : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P)) ↔
        ∃ n : ℤ, η = γ ^ n) := by
  obtain ⟨r, hr, hshift⟩ := boundary_axis_positive_shift_of_boundaryCompact Γ C hInv hc hgeo hB P hP
  obtain ⟨q, hq, hgen⟩ := exists_positive_generator Γ _ (isometry_conjugateAxis P) r hr hshift
  obtain ⟨γ, hγ⟩ := hq.1.1
  refine ⟨q, γ, hq, hgen, hγ,
    primitive_of_least_shift Γ _ (isometry_conjugateAxis P) γ q hq hγ, ?_⟩
  intro η
  constructor
  · intro hη
    obtain ⟨v, hv⟩ := shift_of_line_preserved Γ _ (isometry_conjugateAxis P) η hη
    have hv' : v ∈ AddSubgroup.zmultiples q := hgen ▸ (show v ∈ shifts Γ _ from ⟨η, hv⟩)
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hv'
    refine ⟨n, IsCancelSMul.right_cancel _ _ (conjugateAxis P 0) ?_⟩
    change (η : SL(2, ℝ)) • conjugateAxis P 0 =
      ((γ : SL(2, ℝ)) ^ n) • conjugateAxis P 0
    rw [hv, zpow_smul_axis γ _ q hγ]
    congr 1
    simpa only [zsmul_eq_mul, zero_add] using hn.symm
  · rintro ⟨n, rfl⟩ t
    exact ⟨t + n * q, (zpow_smul_axis γ _ q hγ n t).symm⟩

/-- The raw original PrimitiveAxis has this exact boundary-line parametrization. -/
theorem exists_boundary_primitiveAxis_of_boundaryCompact (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ u : WP.External.HyperbolicPacking.PrimitiveAxis (PrimitiveAxisBridge.DeckGroup Γ) univ,
      u.axis = conjugateAxis P := by
  obtain ⟨q, γ, hq, _, hγ, hprim, _⟩ := boundary_axis_generator_of_boundaryCompact Γ C hInv hc hgeo hB P hP
  refine ⟨{ deck := PrimitiveAxisBridge.deckEquiv Γ γ
            axis := conjugateAxis P
            isometry := isometry_conjugateAxis P
            period := q
            period_pos := hq.1.2
            translates := hγ
            in_domain := fun _ => mem_univ _
            primitive := ?_ }, rfl⟩
  intro η m hm he
  apply hprim ((PrimitiveAxisBridge.deckEquiv Γ).symm η) m hm
  have h := congrArg (PrimitiveAxisBridge.deckEquiv Γ).symm he
  simpa only [map_pow, MulEquiv.symm_apply_apply] using h

/-- The original parameter circle realizes the actual boundary component point by point. -/
theorem exists_boundary_circle_homeomorph_of_boundaryCompact (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hB : IsCompact (boundary Γ C)) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ q : ℝ, 0 < q ∧ shifts Γ (conjugateAxis P) = AddSubgroup.zmultiples q ∧
      ∃ e : AddCircle q ≃ₜ boundaryLineTrace Γ C hInv hc P,
        ∀ t : ℝ, (e (t : AddCircle q)).val.val.val =
          OrbitSurface.projection Γ (conjugateAxis P t) := by
  obtain ⟨q, γ, hq, hgen, hγ, _, _⟩ := boundary_axis_generator_of_boundaryCompact Γ C hInv hc hgeo hB P hP
  let f := boundaryComponentParam Γ C hInv hc P hP
  have hf := boundaryComponentParam_openQuotient Γ C hInv hc hgeo P hP
  have hper : Function.Periodic f q := by
    intro t
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact projected_periodic_of_mem_shifts Γ (conjugateAxis P) ⟨γ, hγ⟩ t
  let g : AddCircle q → boundaryLineTrace Γ C hInv hc P := hper.lift
  have hg : Continuous g := isQuotientMap_quotient_mk'.continuous_iff.mpr hf.continuous
  have hi : Function.Injective g := by
    intro x y he
    induction x using Quotient.inductionOn with | _ s =>
    induction y using Quotient.inductionOn with | _ t =>
    have hp := congrArg (fun z : boundaryLineTrace Γ C hInv hc P => z.val.val.val) he
    have hshift := (boundary_axis_fiber Γ C hInv hgeo P hP s t).mp hp
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa only [neg_sub] using (AddSubgroup.zmultiples q).neg_mem
      (show t - s ∈ AddSubgroup.zmultiples q from hgen ▸ hshift)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨t, ht⟩ := hf.surjective z
    exact ⟨(t : AddCircle q), ht⟩
  have : Fact (0 < q) := ⟨hq.1.2⟩
  let e := (isHomeomorph_iff_continuous_bijective.mpr ⟨hg, hi, hs⟩).homeomorph g
  exact ⟨q, hq.1.2, hgen, e, fun _ => rfl⟩

end WP.V5.Stage1.CompactCoreBoundary
