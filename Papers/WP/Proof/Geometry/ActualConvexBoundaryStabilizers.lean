import Papers.WP.Proof.Geometry.ActualConvexBoundaryComponents
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Axial.Periods Axial.PrimitiveRoots Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- A setwise stabilizer of a real unit-speed line acts by a genuine translation.
The potential reversal is excluded by the actual free action. -/
lemma shift_of_line_preserved (a : ℝ → ℍ) (ha : Isometry a) (γ : Γ)
    (hpres : ∀ t, (γ : SL(2, ℝ)) • a t ∈ range a) :
    ∃ r : ℝ, ∀ t, (γ : SL(2, ℝ)) • a t = a (t + r) := by
  obtain ⟨u₀, hu₀⟩ := hpres 0
  obtain ⟨u₁, hu₁⟩ := hpres 1
  have hdist (t u : ℝ) (hu : a u = (γ : SL(2, ℝ)) • a t) (s v : ℝ)
      (hv : a v = (γ : SL(2, ℝ)) • a s) : (u - v) ^ 2 = (t - s) ^ 2 := by
    have h : dist (a u) (a v) = dist (a t) (a s) := by
      rw [hu, hv]
      exact (isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq _ _
    simp only [ha.dist_eq, Real.dist_eq] at h
    exact (_root_.sq_abs (u - v)).symm.trans
      ((congrArg (fun x : ℝ => x ^ 2) h).trans (_root_.sq_abs (t - s)))
  have h01 := hdist 1 u₁ hu₁ 0 u₀ hu₀
  have hcases : u₁ = u₀ + 1 ∨ u₁ = u₀ - 1 := by
    have hh : (u₁ - u₀ - 1) * (u₁ - u₀ + 1) = 0 := by nlinarith only [h01]
    rcases mul_eq_zero.mp hh with hh | hh
    · exact Or.inl (by linarith only [hh])
    · exact Or.inr (by linarith only [hh])
  rcases hcases with hplus | hminus
  · refine ⟨u₀, fun t => ?_⟩
    obtain ⟨u, hu⟩ := hpres t
    have h0 := hdist t u hu 0 u₀ hu₀
    have h1 := hdist t u hu 1 u₁ hu₁
    have hu' : u = t + u₀ := by rw [hplus] at h1; nlinarith only [h0, h1]
    exact hu.symm.trans (congrArg a hu')
  · have hrev (t : ℝ) : (γ : SL(2, ℝ)) • a t = a (-t + u₀) := by
      obtain ⟨u, hu⟩ := hpres t
      have h0 := hdist t u hu 0 u₀ hu₀
      have h1 := hdist t u hu 1 u₁ hu₁
      have hu' : u = -t + u₀ := by rw [hminus] at h1; nlinarith only [h0, h1]
      exact hu.symm.trans (congrArg a hu')
    have hfixed : (γ : SL(2, ℝ)) • a (u₀ / 2) = a (u₀ / 2) := by
      convert hrev (u₀ / 2) using 2; ring
    have hγ : γ = 1 := IsCancelSMul.right_cancel _ _ (a (u₀ / 2))
      (by simpa only [Subgroup.smul_def, one_smul] using hfixed)
    have h0 := hrev 0
    have h1 := hrev 1
    rw [hγ] at h0 h1
    simp only [Subgroup.coe_one, one_smul, neg_zero, zero_add] at h0 h1
    have hh0 := ha.injective h0
    have hh1 := ha.injective h1
    exact False.elim (by linarith only [hh0, hh1])


/-- Every actual boundary-axis fiber is precisely a shift of its full stabilizer. -/
theorem boundary_axis_fiber (C : Set ℍ) (hInv : Invariant Γ C)
    (hgeo : LocallyGeodesicBoundary C) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) (s t : ℝ) :
    OrbitSurface.projection Γ (conjugateAxis P s) =
      OrbitSurface.projection Γ (conjugateAxis P t) ↔
        t - s ∈ shifts Γ (conjugateAxis P) := by
  constructor
  · intro he
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
    have hline : range (conjugateAxis (γ * P)) = range (conjugateAxis P) :=
      boundaryLine_eq_of_meet C hgeo _ _ (smul_boundaryLine Γ C hInv P hP γ) hP
        ⟨conjugateAxis P t,
          ⟨s, by simpa only [conjugateAxis, mul_smul, Subgroup.smul_def] using hγ⟩,
          mem_range_self t⟩
    obtain ⟨r, hr⟩ := shift_of_line_preserved Γ (conjugateAxis P)
      (isometry_conjugateAxis P) γ (fun u => by
        rw [← hline]
        exact ⟨u, by simp only [conjugateAxis, mul_smul]⟩)
    have hr' : s + r = t := (isometry_conjugateAxis P).injective ((hr s).symm.trans hγ)
    exact ⟨γ, fun u => by convert hr u using 2; linarith only [hr']⟩
  · rintro ⟨γ, hγ⟩
    have he := congrArg (OrbitSurface.projection Γ) (hγ s)
    rw [show s + (t - s) = t by ring] at he
    exact (OrbitSurface.projection_smul Γ γ (conjugateAxis P s)).symm.trans he

/-- The real parametrization maps to the actual projected boundary component. -/
def boundaryComponentParam (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) (t : ℝ) :
    boundaryLineTrace Γ C hInv hc P :=
  ⟨boundaryProjection Γ C hInv hc (boundaryLineParam C P hP t),
    ⟨boundaryLineParam C P hP t, mem_range_self t, rfl⟩⟩

omit [IsCancelSMul Γ ℍ] in
lemma boundaryComponentParam_openQuotient (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    IsOpenQuotientMap (boundaryComponentParam Γ C hInv hc P hP) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    obtain ⟨t, ht⟩ := (boundaryLineTrace_mem_iff Γ C hInv hc P hP z).mp hz
    exact ⟨t, Subtype.ext (Subtype.ext (Subtype.ext ht))⟩
  · exact ((boundaryProjection_openQuotient Γ C hInv hc).continuous.comp
      (boundaryLineParam_isometry C P hP).continuous).subtype_mk _
  · exact ((boundaryProjection_openQuotient Γ C hInv hc).isOpenMap.comp
      (boundaryLineParam_openEmbedding C hgeo P hP).isOpenMap).codRestrict _

/-- Compactness of the true component supplies a nonzero period; it is not an input. -/
theorem boundary_axis_positive_shift (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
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
  have := isCompact_iff_compactSpace.mp (boundaryLineTrace_compact Γ C hInv hc hgeo hQ P hP)
  have hcompact : IsCompact (univ : Set ℝ) := by
    simpa using isCompact_univ.image e.symm.continuous
  have hbounded := hcompact.isBounded
  exact NormedSpace.unbounded_univ ℝ ℝ hbounded


variable [DiscreteTopology Γ]

/-- The complete boundary stabilizer, with its actual least positive primitive generator. -/
theorem boundary_axis_generator (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ (q : ℝ) (γ : Γ),
      IsLeast {r : ℝ | r ∈ shifts Γ (conjugateAxis P) ∧ 0 < r} q ∧
      shifts Γ (conjugateAxis P) = AddSubgroup.zmultiples q ∧
      (∀ t, (γ : SL(2, ℝ)) • conjugateAxis P t = conjugateAxis P (t + q)) ∧
      (∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ) ∧
      (∀ η : Γ, (∀ t, (η : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P)) ↔
        ∃ n : ℤ, η = γ ^ n) := by
  obtain ⟨r, hr, hshift⟩ := boundary_axis_positive_shift Γ C hInv hc hgeo hQ P hP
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
theorem exists_boundary_primitiveAxis (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ u : WP.External.HyperbolicPacking.PrimitiveAxis (PrimitiveAxisBridge.DeckGroup Γ) univ,
      u.axis = conjugateAxis P := by
  obtain ⟨q, γ, hq, _, hγ, hprim, _⟩ := boundary_axis_generator Γ C hInv hc hgeo hQ P hP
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
theorem exists_boundary_circle_homeomorph (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∃ q : ℝ, 0 < q ∧ shifts Γ (conjugateAxis P) = AddSubgroup.zmultiples q ∧
      ∃ e : AddCircle q ≃ₜ boundaryLineTrace Γ C hInv hc P,
        ∀ t : ℝ, (e (t : AddCircle q)).val.val.val =
          OrbitSurface.projection Γ (conjugateAxis P t) := by
  obtain ⟨q, γ, hq, hgen, hγ, _, _⟩ := boundary_axis_generator Γ C hInv hc hgeo hQ P hP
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

end WP.Geometry.HyperbolicModel.ConvexDomain
