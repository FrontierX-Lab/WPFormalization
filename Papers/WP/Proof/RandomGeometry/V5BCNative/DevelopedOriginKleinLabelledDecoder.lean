import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRootedDecoder

/-! The original marked folded cusp orbits recover the complete
nonorigin labelling in addition to the finite angle tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- After the original tree is fixed, the exact developed old-root and
origin geometry leave no freedom to permute its physical cusp labels. -/
theorem actual_origin_marked_finite_leaf_label_equiv (t : StrictFiniteTree 0)
    (R S : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z))
    (π : Equiv.Perm (Fin (t.val.1.numLeaves + 1))) (hπ₀ : π 0 = 0) :
    let n : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels n)
    let Q := S.cusps.atlas.scaling (S.cusps.labels n)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ →
    (∀ i, ∃ d : S.cusps.lift.group,
      K (finiteOriginKleinTileCorner t R ((R.leafLabels i).val, 1) 2) =
        finiteOriginKleinTileCorner t S ((S.leafLabels (π i)).val, d) 2) →
    ∀ i, R.leafLabels i = S.leafLabels (π i) := by
  intro n P Q K hPole hOrbits
  have hRoot := hOrbits 0
  rw [hπ₀,R.rootLabel,S.rootLabel] at hRoot
  obtain ⟨d,hD⟩ := actual_origin_marked_address_transport t t R S hN hN A e he hPole hRoot
  intro i
  let V := (R.leafLabels i).val
  have hVleaf : vertexAngles (.inl t.val) V = none := (R.leafLabels i).property
  apply Subtype.ext
  change V = (S.leafLabels (π i)).val
  cases hAddress : V.val with
  | none =>
    have hv : V = rootVertex (.inl t.val) := Subtype.ext hAddress
    have hi : R.leafLabels i = R.leafLabels 0 := Subtype.ext (hv.trans R.rootLabel.symm)
    have hi₀ : i = 0 := R.leafLabels.injective hi
    rw [hi₀,hπ₀,S.rootLabel]
    exact hv
  | some p =>
    have hp := V.property
    rw [hAddress] at hp
    obtain ⟨W,hW,hSame,hCorners⟩ := hD p hp
    have hSrc : addressVertex (.inl t.val) p hp = V := Subtype.ext hAddress.symm
    have hTgt : W = V := Subtype.ext (hW.trans hAddress.symm)
    rw [hSrc] at hSame hCorners
    have hWleaf : vertexAngles (.inl t.val) W = none := by
      cases h : vertexAngles (.inl t.val) W with
      | none => rfl
      | some ab =>
        change (vertexAngles (.inl t.val) V).isSome = _ at hSame
        rw [hVleaf,h] at hSame
        exact Bool.noConfusion hSame
    obtain ⟨f,hf⟩ := hOrbits i
    have hEq : finiteOriginKleinTileCorner t S (W, d) 2 =
        finiteOriginKleinTileCorner t S ((S.leafLabels (π i)).val, f) 2 :=
      (hCorners 2).symm.trans hf
    exact hTgt.symm.trans (actual_origin_folded_vertex_eq_of_labelled_pole t S
      (W, d) hWleaf (π i) f hEq)

/-- For the actual finite realization of a fixed tree, a marked-origin
isometry fixing the old-root label cannot realize a nontrivial
permutation of the originally retained cusp labels. -/
theorem actual_origin_marked_finite_label_permutation_eq_one (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* R.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z))
    (π : Equiv.Perm (Fin (t.val.1.numLeaves + 1))) (hπ₀ : π 0 = 0) :
    let n : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels n)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    K (originKleinPole P⁻¹) = originKleinPole P⁻¹ →
    (∀ i, ∃ d : R.cusps.lift.group,
      K (finiteOriginKleinTileCorner t R ((R.leafLabels i).val, 1) 2) =
        finiteOriginKleinTileCorner t R ((R.leafLabels (π i)).val, d) 2) →
    π = 1 := by
  intro n P K hPole hOrbits
  have h := actual_origin_marked_finite_leaf_label_equiv t R R hN A e he π hπ₀ hPole hOrbits
  apply Equiv.ext
  intro i
  exact (R.leafLabels.injective (h i)).symm

end WP.V5.Brownian.BC
