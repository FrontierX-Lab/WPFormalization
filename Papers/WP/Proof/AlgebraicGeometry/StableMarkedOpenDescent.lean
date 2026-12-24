import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian
import Mathlib.AlgebraicGeometry.Gluing

/-! Gluing marked family isomorphisms along an actual open cover of their base. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X Y : Scheme.{0}} {n : ℕ}

/-- An isomorphism between two fixed marked families descends uniquely from
the open cover when the local morphisms and their inverses agree on the
literal overlaps of the pulled-back covers of the two total schemes. -/
theorem markedFamilyIso_glue_openCover
    (𝒰 : S.OpenCover) (p : X ⟶ S) (q : Y ⟶ S)
    (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S)
    (A : ∀ i : 𝒰.I₀, MarkedFamilyIso (pullback.snd p (𝒰.f i))
      (pullback.snd q (𝒰.f i)) (cartesianMarks p (𝒰.f i) s hs)
      (cartesianMarks q (𝒰.f i) t ht))
    (hA : ∀ i j : 𝒰.I₀,
      pullback.fst (pullback.fst p (𝒰.f i)) (pullback.fst p (𝒰.f j)) ≫
          (A i).iso.hom ≫ pullback.fst q (𝒰.f i) =
        pullback.snd (pullback.fst p (𝒰.f i)) (pullback.fst p (𝒰.f j)) ≫
          (A j).iso.hom ≫ pullback.fst q (𝒰.f j))
    (hAInv : ∀ i j : 𝒰.I₀,
      pullback.fst (pullback.fst q (𝒰.f i)) (pullback.fst q (𝒰.f j)) ≫
          (A i).iso.inv ≫ pullback.fst p (𝒰.f i) =
        pullback.snd (pullback.fst q (𝒰.f i)) (pullback.fst q (𝒰.f j)) ≫
          (A j).iso.inv ≫ pullback.fst p (𝒰.f j)) :
    ∃! a : MarkedFamilyIso p q s t, ∀ i, a.cartesian (𝒰.f i) hs ht = A i := by
  let XCover : X.OpenCover := 𝒰.pullback₁ p
  let YCover : Y.OpenCover := 𝒰.pullback₁ q
  let forward (i : 𝒰.I₀) := (A i).iso.hom ≫ pullback.fst q (𝒰.f i)
  let backward (i : 𝒰.I₀) := (A i).iso.inv ≫ pullback.fst p (𝒰.f i)
  let H : X ⟶ Y := XCover.glueMorphisms forward hA
  let I : Y ⟶ X := YCover.glueMorphisms backward hAInv
  have hH (i : 𝒰.I₀) : pullback.fst p (𝒰.f i) ≫ H = forward i :=
    XCover.ι_glueMorphisms forward hA i
  have hI (i : 𝒰.I₀) : pullback.fst q (𝒰.f i) ≫ I = backward i :=
    YCover.ι_glueMorphisms backward hAInv i
  let a : MarkedFamilyIso p q s t := {
    iso := {
      hom := H
      inv := I
      hom_inv_id := by
        apply XCover.hom_ext
        intro i
        change pullback.fst p (𝒰.f i) ≫ (H ≫ I) = pullback.fst p (𝒰.f i) ≫ 𝟙 X
        rw [← Category.assoc, hH i]
        dsimp only [forward]
        rw [Category.assoc, hI i]
        dsimp only [backward]
        rw [← Category.assoc, (A i).iso.hom_inv_id, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply YCover.hom_ext
        intro i
        change pullback.fst q (𝒰.f i) ≫ (I ≫ H) = pullback.fst q (𝒰.f i) ≫ 𝟙 Y
        rw [← Category.assoc, hI i]
        dsimp only [backward]
        rw [Category.assoc, hH i]
        dsimp only [forward]
        rw [← Category.assoc, (A i).iso.inv_hom_id, Category.id_comp, Category.comp_id]
    }
    hom_over := by
      apply XCover.hom_ext
      intro i
      change pullback.fst p (𝒰.f i) ≫ (H ≫ q) = pullback.fst p (𝒰.f i) ≫ p
      rw [← Category.assoc, hH i]
      dsimp only [forward]
      rw [Category.assoc, pullback.condition, ← Category.assoc, (A i).hom_over,
        pullback.condition]
    marks j := by
      apply 𝒰.hom_ext
      intro i
      change 𝒰.f i ≫ (s j ≫ H) = 𝒰.f i ≫ t j
      rw [← Category.assoc, ← cartesianMarks_fst p (𝒰.f i) s hs j,
        Category.assoc, hH i]
      dsimp only [forward]
      rw [← Category.assoc, (A i).marks j, cartesianMarks_fst]
  }
  refine ⟨a, fun i => ?_, fun b hb => ?_⟩
  · apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply pullback.hom_ext
    · rw [MarkedFamilyIso.cartesian_hom_fst]
      exact hH i
    · exact (MarkedFamilyIso.hom_over _).trans (A i).hom_over.symm
  · apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply XCover.hom_ext
    intro i
    let j : 𝒰.I₀ := i
    change pullback.fst p (𝒰.f j) ≫ b.iso.hom = pullback.fst p (𝒰.f j) ≫ H
    rw [hH j, ← MarkedFamilyIso.cartesian_hom_fst b (𝒰.f j) hs ht]
    exact congrArg (fun a => a.iso.hom ≫ pullback.fst q (𝒰.f j)) (hb j)

end WP.AlgebraicGeometry.MarkedCurves
