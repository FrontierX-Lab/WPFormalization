import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerTestRingHomCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerSectionMapDetection

/-! Recovering the two inverse identities from the original marked tests. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

section Restrictions

variable {X Y S P U : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S) (t : P ⟶ S)
    (k : U ⟶ P) (j : U ⟶ S) (h : k ≫ t = j)

private theorem restrictArrow (a : pullback p t ⟶ pullback q t)
    (ha : a ≫ pullback.snd q t = pullback.snd p t)
    (f : pullback p j ⟶ pullback q j) (hf : f ≫ pullback.snd q j = pullback.snd p j)
    (hx : f ≫ pullback.fst q j = markedCartesianRestriction p t k j h ≫ a ≫ pullback.fst q t) :
    markedCartesianRestriction p t k j h ≫ a = f ≫ markedCartesianRestriction q t k j h := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, markedCartesianRestriction_fst, hx]
  · rw [Category.assoc, ha, Category.assoc, markedCartesianRestriction, markedCartesianRestriction,
      pullback.lift_snd, pullback.lift_snd, ← Category.assoc, hf]

private theorem restrictComposition
    (a : pullback p t ⟶ pullback q t) (b : pullback q t ⟶ pullback p t)
    (ha : a ≫ pullback.snd q t = pullback.snd p t)
    (hb : b ≫ pullback.snd p t = pullback.snd q t)
    (f : pullback p j ⟶ pullback q j) (g : pullback q j ⟶ pullback p j)
    (hf : f ≫ pullback.snd q j = pullback.snd p j)
    (hg : g ≫ pullback.snd p j = pullback.snd q j)
    (hfg : f ≫ g = 𝟙 _)
    (hx : f ≫ pullback.fst q j = markedCartesianRestriction p t k j h ≫ a ≫ pullback.fst q t)
    (hy : g ≫ pullback.fst p j = markedCartesianRestriction q t k j h ≫ b ≫ pullback.fst p t) :
    pullback.fst (pullback.snd p t) k ≫ a ≫ b = pullback.fst (pullback.snd p t) k ≫ 𝟙 _ := by
  have h₁ := restrictArrow p q t k j h a ha f hf hx
  have h₂ := restrictArrow q p t k j h b hb g hg hy
  have hz : markedCartesianRestriction p t k j h ≫ a ≫ b =
      markedCartesianRestriction p t k j h := by
    rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc, hfg, Category.id_comp]
  let u := pullback.fst (pullback.snd p t) k
  let v := pullback.snd (pullback.snd p t) k
  have hcond : u ≫ pullback.snd p t = v ≫ k := pullback.condition
  have hu : (u ≫ pullback.fst p t) ≫ p = v ≫ j := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← h, ← Category.assoc]
    exact congrArg (· ≫ t) hcond
  let l := pullback.lift _ _ hu
  have hl : l ≫ markedCartesianRestriction p t k j h = u := by
    apply pullback.hom_ext
    · rw [Category.assoc, markedCartesianRestriction_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc]
      rw [show l ≫ pullback.snd p j = v from pullback.lift_snd _ _ _]
      exact hcond.symm
  change u ≫ a ≫ b = u ≫ 𝟙 _
  rw [← hl, Category.assoc, hz, Category.comp_id]

end Restrictions

variable {R D : Type} [CommRing R] [Algebra ℂ R] [CommRing D] [Algebra R D]
    {g n : ℕ} (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (X : ∀ (T : Type) [CommRing T] [Algebra R T], Type w)
    (ρ : ∀ (T : Type) [CommRing T] [Algebra R T], X T → (D →ₐ[R] T))
    (a : ∀ (T : Type) [CommRing T] [Algebra R T], X T →
      (cartesianStableFamily F (Spec.algebraMap R T) ≅
        cartesianStableFamily H (Spec.algebraMap R T)))

local notation "t" => Spec.algebraMap R D
local notation "p" => F.prestable.projection
local notation "q" => H.prestable.projection

/-- A pair of relative maps recovering the two opposite marked arrows compose to
the identity, with no flatness assumption on the jointly detecting scalar tests. -/
theorem actualStablePowerRecovery_comp_id {m : ℕ}
    (hRange : 2 < 2 * g + n) (hF : ActualStablePowerPresentations F m)
    (hj : ∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0)
    (A : pullback p t ⟶ pullback q t) (B : pullback q t ⟶ pullback p t)
    (hA : A ≫ pullback.snd q t = pullback.snd p t)
    (hB : B ≫ pullback.snd p t = pullback.snd q t)
    (hf : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      (a T x).hom.iso.hom ≫ pullback.fst q (Spec.algebraMap R T) =
        markedCartesianRestriction p t (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom))
          (Spec.algebraMap R T) (actualSpecMap_algHom_over (ρ T x)) ≫ A ≫ pullback.fst q t)
    (hg : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      (a T x).inv.iso.hom ≫ pullback.fst p (Spec.algebraMap R T) =
        markedCartesianRestriction q t (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom))
          (Spec.algebraMap R T) (actualSpecMap_algHom_over (ρ T x)) ≫ B ≫ pullback.fst p t) :
    A ≫ B = 𝟙 _ := by
  let : Algebra ℂ D := ((algebraMap R D).comp (algebraMap ℂ R)).toAlgebra
  let : IsProper (cartesianStableFamily F t).prestable.projection :=
    (cartesianStableFamily F t).prestable.proper
  have hAB : (A ≫ B) ≫ pullback.snd p t = pullback.snd p t := by
    rw [Category.assoc, hB, hA]
  refine actualStablePowerSectionTests_hom_ext (cartesianStableFamily F t) hRange
    (cartesianStableFamily F t).prestable.projection
    (A ≫ B) (𝟙 _) hAB (Category.id_comp _) m ?_
  intro d hd z hz test
  refine exists_actualStablePowerTest_uniformJointDetection_of_presentations
    F m hF d hd D X ρ hj z hz ?_
  intro T _ _ x
  refine test T (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom)) ?_
  have hi := congrArg (fun e => e.iso.hom) (a T x).hom_inv_id
  exact restrictComposition p q t _ _ (actualSpecMap_algHom_over (ρ T x)) A B hA hB
    (a T x).hom.iso.hom (a T x).inv.iso.hom (a T x).hom.hom_over (a T x).inv.hom_over
    hi (hf T x) (hg T x)

/-- Thus the two relative maps are mutually inverse over the parameter base. -/
theorem actualStablePowerRecovery_inverse {m k : ℕ}
    (hRange : 2 < 2 * g + n) (hF : ActualStablePowerPresentations F m)
    (hH : ActualStablePowerPresentations H k)
    (hj : ∀ y, (∀ (T : Type) [CommRing T] [Algebra R T] (x : X T), ρ T x y = 0) → y = 0)
    (A : pullback p t ⟶ pullback q t) (B : pullback q t ⟶ pullback p t)
    (hA : A ≫ pullback.snd q t = pullback.snd p t)
    (hB : B ≫ pullback.snd p t = pullback.snd q t)
    (hf : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      (a T x).hom.iso.hom ≫ pullback.fst q (Spec.algebraMap R T) =
        markedCartesianRestriction p t (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom))
          (Spec.algebraMap R T) (actualSpecMap_algHom_over (ρ T x)) ≫ A ≫ pullback.fst q t)
    (hg : ∀ (T : Type) [CommRing T] [Algebra R T] (x : X T),
      (a T x).inv.iso.hom ≫ pullback.fst p (Spec.algebraMap R T) =
        markedCartesianRestriction q t (Spec.map (CommRingCat.ofHom (ρ T x).toRingHom))
          (Spec.algebraMap R T) (actualSpecMap_algHom_over (ρ T x)) ≫ B ≫ pullback.fst p t) :
    A ≫ B = 𝟙 _ ∧ B ≫ A = 𝟙 _ := by
  refine ⟨actualStablePowerRecovery_comp_id F H X ρ a hRange hF hj A B hA hB hf hg, ?_⟩
  exact actualStablePowerRecovery_comp_id H F X ρ (fun T _ _ x => (a T x).symm)
    hRange hH hj B A hB hA hg hf

end WP.AlgebraicGeometry.MarkedCurves
