import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransitionTriple

/-! Over the actual triple tensor spectrum the original cocycle is an
equation of marked-family isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev left := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev right := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))

variable (a : cartesianStableFamily F (left (R := R) (S := S)) ≅
    cartesianStableFamily F (right (R := R) (S := S)))

private abbrev f₀ := affineTriplePair₁₂ R S ≫ affineOverlapLeft R S
private abbrev f₁ := affineTriplePair₁₂ R S ≫ affineOverlapRight R S
private abbrev f₂ := affineTriplePair₂₃ R S ≫ affineOverlapRight R S

private abbrev c₀₁ := actualAffineStableCechRestriction F a (affineTriplePair₁₂ R S)
  (f₀ (R := R) (S := S)) (f₁ (R := R) (S := S)) rfl rfl
private abbrev c₁₂ := actualAffineStableCechRestriction F a (affineTriplePair₂₃ R S)
  (f₁ (R := R) (S := S)) (f₂ (R := R) (S := S)) (affineTriple_middleLeg R S).symm rfl
private abbrev c₀₂ := actualAffineStableCechRestriction F a (affineTriplePair₁₃ R S)
  (f₀ (R := R) (S := S)) (f₂ (R := R) (S := S))
  (affineTriple_firstLeg R S).symm (affineTriple_lastLeg R S).symm

set_option maxHeartbeats 1300000 in
-- Each source and target is a literal Cartesian family on the original triple.
/-- The three actual marked transition isomorphisms compose on the triple spectrum. -/
theorem actualAffineStableCechRestriction_triple
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    c₀₁ F a ≪≫ c₁₂ F a = c₀₂ F a := by
  apply Iso.ext
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  let q := F.prestable.projection
  let u₀ := f₀ (R := R) (S := S)
  let u₁ := f₁ (R := R) (S := S)
  let u₂ := f₂ (R := R) (S := S)
  let x := pullback.fst q u₀
  let s := pullback.snd q u₀
  let hx : x ≫ q = s ≫ u₀ := pullback.condition
  let y := (c₀₁ F a).hom.iso.hom ≫ pullback.fst q u₁
  let z := (c₀₁ F a).hom.iso.hom
  let z' := (c₁₂ F a).hom.iso.hom
  let d := (c₀₂ F a).hom.iso.hom
  have hzs : z ≫ pullback.snd q u₁ = s := (c₀₁ F a).hom.hom_over
  have hz's : z' ≫ pullback.snd q u₂ = pullback.snd q u₁ := (c₁₂ F a).hom.hom_over
  have hds : d ≫ pullback.snd q u₂ = s := (c₀₂ F a).hom.hom_over
  have hy : y ≫ q = s ≫ u₁ := by
    change (z ≫ pullback.fst q u₁) ≫ q = s ≫ u₁
    rw [Category.assoc, pullback.condition, ← Category.assoc, hzs]
  have hₓ : pullback.lift x s hx = 𝟙 _ := by
    apply pullback.hom_ext <;>
      simp only [pullback.lift_fst, pullback.lift_snd, Category.id_comp, x, s]
  have hᵧ : pullback.lift y s hy = z := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans hzs.symm
  have h01 := actualAffineStableCechRestriction_total F a (affineTriplePair₁₂ R S)
    u₀ u₁ rfl rfl s x hx
  have h12 := actualAffineStableCechRestriction_total F a (affineTriplePair₂₃ R S)
    u₁ u₂ (affineTriple_middleLeg R S).symm rfl s y hy
  have h02 := actualAffineStableCechRestriction_total F a (affineTriplePair₁₃ R S)
    u₀ u₂ (affineTriple_firstLeg R S).symm (affineTriple_lastLeg R S).symm s x hx
  have hT := actualAffineStableCechTransport_triple F a h s x hx
  rw [hₓ, Category.id_comp] at h01 h02
  rw [hᵧ] at h12
  change y = _ at h01
  change z ≫ z' ≫ pullback.fst q u₂ = _ at h12
  change d ≫ pullback.fst q u₂ = _ at h02
  change z ≫ z' = d
  apply pullback.hom_ext
  · rw [Category.assoc, h12, h02]
    let P (b : pullback q u₀ ⟶ F.prestable.curve) :=
      ∀ hb : b ≫ q = (s ≫ affineTriplePair₂₃ R S) ≫ affineOverlapLeft R S,
        actualAffineStableCechTransport F a (s ≫ affineTriplePair₂₃ R S) b hb =
          actualAffineStableCechTransport F a (s ≫ affineTriplePair₁₃ R S) x
            (by rw [hx, Category.assoc, ← affineTriple_firstLeg R S])
    have hP : P (actualAffineStableCechTransport F a (s ≫ affineTriplePair₁₂ R S) x hx) :=
      fun _ => hT
    exact (Eq.mp (congrArg P h01.symm) hP) _
  · rw [Category.assoc, hz's, hzs, hds]

/-- Present the actual marked triple cocycle in any equal descriptions of
the three actual ground maps, including the original scalar maps. -/
theorem actualAffineStableCechRestriction_triple_of_legs
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a)
    {v₀ v₁ v₂ : Spec (CommRingCat.of (S ⊗[R] (S ⊗[R] S))) ⟶ Spec (CommRingCat.of S)}
    (h₀ : f₀ (R := R) (S := S) = v₀) (h₁ : f₁ (R := R) (S := S) = v₁)
    (h₂ : f₂ (R := R) (S := S) = v₂) :
    actualAffineStableCechRestriction F a (affineTriplePair₁₂ R S) v₀ v₁ h₀ h₁ ≪≫
      actualAffineStableCechRestriction F a (affineTriplePair₂₃ R S) v₁ v₂
        ((affineTriple_middleLeg R S).symm.trans h₁) h₂ =
    actualAffineStableCechRestriction F a (affineTriplePair₁₃ R S) v₀ v₂
      ((affineTriple_firstLeg R S).symm.trans h₀) ((affineTriple_lastLeg R S).symm.trans h₂) := by
  subst v₀
  subst v₁
  subst v₂
  exact actualAffineStableCechRestriction_triple F a h

end WP.AlgebraicGeometry.MarkedCurves
