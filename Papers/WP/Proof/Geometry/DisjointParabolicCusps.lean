import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis

/-- The genuine original projected displacement region of an actual deck element. -/
def cuspRegion (Γ : Subgroup SL(2, ℝ)) (e : ℝ) (γ : Γ) : Set (OrbitSurface Γ) :=
  OrbitSurface.projection Γ '' displacementRegion γ e

/-- Actual nonidentity parabolic matrices which are not proper positive
powers in the original group. This is a property of existing group elements. -/
def primitiveParabolics (Γ : Subgroup SL(2, ℝ)) : Set Γ :=
  {γ | γ ≠ 1 ∧ |Matrix.trace (γ : SL(2, ℝ)).val| = 2 ∧
    ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ}

theorem isOpen_cuspRegion (Γ : Subgroup SL(2, ℝ)) (e : ℝ) (γ : Γ) :
    IsOpen (cuspRegion Γ e γ) :=
  (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ (isOpen_displacementRegion γ e)

/-- Intersecting primitive parabolic cusp regions coincide. The conclusion
comes from actual small-mover commutativity and the computed centralizer,
without a separately assumed disjoint-cusp or finite-type statement. -/
theorem primitive_conjugate_of_cuspRegion_inter (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : e ≤ 1 / 4)
    (γ δ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (p : OrbitSurface Γ) (hpγ : p ∈ cuspRegion Γ e γ) (hpδ : p ∈ cuspRegion Γ e δ) :
    ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹ := by
  obtain ⟨x,hx,hxp⟩ := hpγ
  obtain ⟨y,hy,hyp⟩ := hpδ
  obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp (hxp.trans hyp.symm)
  let η : Γ := b⁻¹ * δ * b
  have hηne : η ≠ 1 := by
    intro hh
    have heq : (MulAut.conj b⁻¹) δ = (MulAut.conj b⁻¹) 1 := by
      simpa only [MulAut.conj_apply,inv_inv,map_one] using hh
    exact hδ.1 ((MulAut.conj b⁻¹).injective heq)
  have hηprim : ∀ a : Γ, ∀ k : ℕ, 2 ≤ k → a ^ k ≠ η := by
    simpa only [inv_inv] using primitive_conjugate b⁻¹ δ hδ.2.2
  have hxγ : dist x ((γ : SL(2, ℝ)) • x) < 1 / 2 := by
    change dist x ((γ : SL(2, ℝ)) • x) < 2 * e at hx
    linarith
  have hxη : dist x ((η : SL(2, ℝ)) • x) < 1 / 2 := by
    have hd := (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq x ((η : SL(2, ℝ)) • x)
    have heta : (b : SL(2, ℝ)) • ((η : SL(2, ℝ)) • x) =
        (δ : SL(2, ℝ)) • y := by
      change (b : SL(2, ℝ)) •
        (((b : SL(2, ℝ))⁻¹ * (δ : SL(2, ℝ)) * (b : SL(2, ℝ))) • x) = _
      simp only [mul_smul,smul_inv_smul]
      change (δ : SL(2, ℝ)) • (b • x) = _
      rw [hb]
    change (b : SL(2, ℝ)) • x = y at hb
    rw [heta,hb] at hd
    change dist y ((δ : SL(2, ℝ)) • y) < 2 * e at hy
    linarith
  have hc := deck_commute_of_small_displacement Γ γ η x hxγ hxη
  have hform := primitive_parabolic_eq_or_inv_of_commute Γ γ η hγ.1 hγ.2.1 hγ.2.2
    hηne hηprim hc
  refine ⟨b,?_⟩
  have hrestore : δ = b * η * b⁻¹ := by dsimp [η]; group
  rcases hform with h | h
  · exact Or.inl (by rwa [h] at hrestore)
  · exact Or.inr (by rwa [h] at hrestore)

/-- Actual conjugation and orientation reversal preserve the projected region. -/
theorem cuspRegion_eq_of_conjugate_or_inverse (Γ : Subgroup SL(2, ℝ)) (e : ℝ)
    (γ δ : Γ) (h : ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹) :
    cuspRegion Γ e γ = cuspRegion Γ e δ := by
  obtain ⟨b,h | h⟩ := h
  · rw [h]
    exact (projected_displacementRegion_conjugate Γ b γ e).symm
  · rw [h]
    change OrbitSurface.projection Γ '' displacementRegion γ e = _
    rw [show cuspRegion Γ e (b * γ⁻¹ * b⁻¹) =
      OrbitSurface.projection Γ '' displacementRegion (γ : SL(2, ℝ))⁻¹ e by
        exact projected_displacementRegion_conjugate Γ b γ⁻¹ e]
    rw [displacementRegion_inv]

/-- Intersecting actual primitive parabolic cusp regions coincide. -/
theorem cuspRegion_eq_of_inter (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : e ≤ 1 / 4)
    (γ δ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ)
    (p : OrbitSurface Γ) (hpγ : p ∈ cuspRegion Γ e γ) (hpδ : p ∈ cuspRegion Γ e δ) :
    cuspRegion Γ e γ = cuspRegion Γ e δ := by
  exact cuspRegion_eq_of_conjugate_or_inverse Γ e γ δ
    (primitive_conjugate_of_cuspRegion_inter Γ e he γ δ hγ hδ p hpγ hpδ)

/-- The family contains actual subsets of the original surface, identifying
coincident regions extensionally rather than postulating an end index set. -/
def cuspRegions (Γ : Subgroup SL(2, ℝ)) (e : ℝ) : Set (Set (OrbitSurface Γ)) :=
  cuspRegion Γ e '' primitiveParabolics Γ

theorem cuspRegions_pairwiseDisjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : e ≤ 1 / 4) :
    Set.PairwiseDisjoint (cuspRegions Γ e) id := by
  rintro _ ⟨γ,hγ,rfl⟩ _ ⟨δ,hδ,rfl⟩ hne
  apply Set.disjoint_left.mpr
  intro p hpγ hpδ
  exact hne (cuspRegion_eq_of_inter Γ e he γ δ hγ hδ p hpγ hpδ)

end WP.Geometry.HyperbolicCusps
