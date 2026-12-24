import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointCommonShortAffineChart

/-! Actual common short cubic models on the Zariski site of an arbitrary complex scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
  (F G : StableMarkedCurveFamily S 1 1) (z : S)

/-- Every original point has one actual affine open chart over the same complex base on which
both original stable families have punctured short Weierstrass models. -/
theorem exists_actualStableOnePointCommonShortSchemeChart :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (j : Spec (CommRingCat.of R) ⟶ S) (A B A' B' : R),
      IsOpenImmersion j ∧ z ∈ Set.range j ∧ j ≫ p = Spec.algebraMap ℂ R ∧
      (IsUnit A ∨ IsUnit B) ∧ (IsUnit A' ∨ IsUnit B') ∧
      let F' := cartesianStableFamily F j
      let G' := cartesianStableFamily G j
      Nonempty (MarkedFamilyIso F'.prestable.projection (toBase R A B)
          F'.prestable.marks (fun _ => mark R A B)) ∧
      Nonempty (MarkedFamilyIso G'.prestable.projection (toBase R A' B')
          G'.prestable.marks (fun _ => mark R A' B')) := by
  let V := S.affineOpenCover
  let k := V.idx z
  let R := V.X k
  let j := V.f k
  let φ : ℂ →+* R := (Spec.preimage (j ≫ p)).hom
  let : Algebra ℂ R := φ.toAlgebra
  obtain ⟨x, hx⟩ := V.covers z
  let F₁ : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1 := cartesianStableFamily F j
  let G₁ : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1 := cartesianStableFamily G j
  obtain ⟨u, v, A, B, A', B', hx', hAB, hA'B', ⟨EF⟩, ⟨EG⟩⟩ :=
    exists_actualStableOnePointCommonShortAffineChart (R := R) F₁ G₁ x
  let T := actualPrincipalIntersectionRing u v
  let i := actualPrincipalInclusion (u * v)
  let w := i ≫ j
  let : Algebra ℂ T := ((algebraMap R T).comp φ).toAlgebra
  have hOver : w ≫ p = Spec.algebraMap ℂ T := by
    rw [show w = i ≫ j from rfl, Category.assoc]
    have hp : Spec.map (CommRingCat.ofHom φ) = j ≫ p := Spec.map_preimage (j ≫ p)
    rw [← hp]
    change Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom ((algebraMap R T).comp φ))
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨y, hy⟩ := hx'
  have hw : z ∈ Set.range w := ⟨y, by
    change j (i y) = z
    rw [hy, hx]⟩
  let CF := iteratedCartesianMarkedIso F.prestable.projection j i F.prestable.marks
    F.prestable.section_eq
  let CG := iteratedCartesianMarkedIso G.prestable.projection j i G.prestable.marks
    G.prestable.section_eq
  refine ⟨T, inferInstance, inferInstance, w, A, B, A', B', ?_, hw, hOver, hAB, hA'B',
    ⟨CF.symm.trans EF⟩, ⟨CG.symm.trans EG⟩⟩
  change IsOpenImmersion (i ≫ j)
  let : IsOpenImmersion j := V.map_prop k
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
