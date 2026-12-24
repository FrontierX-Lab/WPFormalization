import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Detecting equality of two points on the same fibre of a scheme morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S : Scheme.{0}} (c : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ S)

private theorem cancelPoint {T V : Scheme.{0}} {f : T ⟶ S}
    (d : pullback p f ⟶ V) [Mono d] (v : V ⟶ Y) (r : V ⟶ T)
    (H : IsPullback v r q f)
    (h₁ : d ≫ v = pullback.fst p f ≫ c) (h₂ : d ≫ r = pullback.snd p f)
    (a b : T ⟶ X) (ha : a ≫ p = f) (hb : b ≫ p = f) (he : a ≫ c = b ≫ c) : a = b := by
  let u := pullback.lift a (𝟙 T) (ha.trans (Category.id_comp f).symm)
  let w := pullback.lift b (𝟙 T) (hb.trans (Category.id_comp f).symm)
  have hu : u ≫ pullback.fst p f = a := pullback.lift_fst _ _ _
  have hw : w ≫ pullback.fst p f = b := pullback.lift_fst _ _ _
  have hu' : u ≫ pullback.snd p f = 𝟙 T := pullback.lift_snd _ _ _
  have hw' : w ≫ pullback.snd p f = 𝟙 T := pullback.lift_snd _ _ _
  have e : u = w := by
    apply (cancel_mono d).mp
    apply H.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, ← Category.assoc w, hu, hw, he]
    · rw [Category.assoc, Category.assoc, h₂, hu', hw']
  exact hu.symm.trans ((congrArg (· ≫ pullback.fst p f) e).trans hw)

/-- For topological injectivity it suffices to compute a Cartesian target
and a monomorphism over every algebraically closed field. -/
theorem actualCartesianGeometricInjectivity (hc : c ≫ q = p)
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Spec (CommRingCat.of K) ⟶ S),
      ∃ (V : Scheme.{0}) (d : pullback p f ⟶ V) (v : V ⟶ Y)
        (r : V ⟶ Spec (CommRingCat.of K)), Mono d ∧ IsPullback v r q f ∧
          d ≫ v = pullback.fst p f ≫ c ∧ d ≫ r = pullback.snd p f) :
    Function.Injective c := by
  intro x y h
  obtain ⟨z, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := c) x y h
  let W := pullback c c
  let k := W.residueField z
  let K := AlgebraicClosure k
  let t := IsLocalRing.closedPoint K
  let u := Spec.algebraMap k K ≫ W.fromSpecResidueField z
  have hu : u t = z := W.fromSpecResidueField_apply z (Spec.algebraMap k K t)
  let a := u ≫ pullback.fst c c
  let b := u ≫ pullback.snd c c
  have he : a ≫ c = b ≫ c := by
    calc
      a ≫ c = u ≫ (pullback.fst c c ≫ c) := Category.assoc _ _ _
      _ = u ≫ (pullback.snd c c ≫ c) := congrArg (u ≫ ·) pullback.condition
      _ = b ≫ c := (Category.assoc _ _ _).symm
  have hb : b ≫ p = a ≫ p := by
    rw [← hc, ← Category.assoc, ← Category.assoc a, he]
  obtain ⟨V, d, v, r, hd, hV, h₁, h₂⟩ := H K (a ≫ p)
  have e := cancelPoint c p q d v r hV h₁ h₂ a b rfl hb he
  have ea : a t = x := (congrArg (pullback.fst c c) hu).trans hx
  have eb : b t = y := (congrArg (pullback.snd c c) hu).trans hy
  exact ea.symm.trans ((congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f t) e).trans eb)

end WP.AlgebraicGeometry.MarkedCurves
