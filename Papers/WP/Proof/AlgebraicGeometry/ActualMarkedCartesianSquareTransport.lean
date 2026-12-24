import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction

/-! Transport of a marked Cartesian arrow along any commuting square of bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T L W : Scheme.{0}} {g n : ℕ}
  (F : StableMarkedCurveFamily S g n) (B : StableMarkedCurveFamily T g n)
  (y : T ⟶ S) (i : L ⟶ T) (j : W ⟶ S) (k : L ⟶ W)

private abbrev q {V : Scheme.{0}} (G : StableMarkedCurveFamily V g n) := G.prestable.projection
private abbrev m {V : Scheme.{0}} (G : StableMarkedCurveFamily V g n) := G.prestable.marks

set_option maxHeartbeats 2000000 in
-- The equality of the two composites is needed to paste further pullback squares.
/-- Pulling a marked Cartesian arrow along a commuting square again gives a marked
Cartesian arrow, with its original projection to the total space. -/
theorem actualMarkedCartesianSquareTransport (v : B.prestable.curve ⟶ F.prestable.curve)
    (P : IsPullback v (q B) (q F) y) (hm : ∀ a, m B a ≫ v = y ≫ m F a)
    (e : k ≫ j = i ≫ y) :
    let C := cartesianStableFamily B i
    let D := cartesianStableFamily F j
    let A := cartesianStableFamily D k
    ∃ w : MarkedFamilyIso (q C) (q A) (m C) (m A),
      (w.iso.hom ≫ pullback.fst (q D) k) ≫ pullback.fst (q F) j =
        pullback.fst (q B) i ≫ v := by
  let C := cartesianStableFamily B i
  let D := cartesianStableFamily F j
  let A := cartesianStableFamily D k
  let f := pullback.fst (q B) i
  let d := pullback.fst (q F) j
  have H : IsPullback (f ≫ v) (q C) (q F) (k ≫ j) := by
    rw [e]
    exact (IsPullback.of_hasPullback (q B) i).paste_horiz P
  let u := pullback.lift (f ≫ v) (q C ≫ k) (H.w.trans (Category.assoc _ _ _).symm)
  have hu : u ≫ d = f ≫ v := pullback.lift_fst _ _ _
  have hp : u ≫ q D = q C ≫ k := pullback.lift_snd _ _ _
  have Q : IsPullback u (q C) (q D) k := by
    have h : IsPullback (u ≫ d) (q C) (q F) (k ≫ j) := by rw [hu]; exact H
    exact h.of_right hp (IsPullback.of_hasPullback (q F) j)
  have hmarks (a : Fin n) : m C a ≫ u = k ≫ m D a := by
    have hf : m C a ≫ f = i ≫ m B a :=
      cartesianMarks_fst (q B) i (m B) B.prestable.section_eq a
    have hd : m D a ≫ d = j ≫ m F a :=
      cartesianMarks_fst (q F) j (m F) F.prestable.section_eq a
    have hc : m C a ≫ q C = 𝟙 _ := C.prestable.section_eq a
    have ht : m D a ≫ q D = 𝟙 _ := D.prestable.section_eq a
    apply pullback.hom_ext
    · change (m C a ≫ u) ≫ d = (k ≫ m D a) ≫ d
      rw [Category.assoc, hu, ← Category.assoc, hf, Category.assoc, hm, Category.assoc k,
        hd, ← Category.assoc k, e, Category.assoc]
    · change (m C a ≫ u) ≫ q D = (k ≫ m D a) ≫ q D
      rw [Category.assoc, hp, ← Category.assoc, hc, Category.id_comp, Category.assoc, ht,
        Category.comp_id]
  have hw (a : Fin n) : m C a ≫ Q.isoPullback.hom = m A a := by
    change m C a ≫ Q.isoPullback.hom =
      cartesianMarks (q D) k (m D) D.prestable.section_eq a
    apply pullback.hom_ext
    · rw [Category.assoc, Q.isoPullback_hom_fst, cartesianMarks_fst, hmarks]
    · rw [Category.assoc, Q.isoPullback_hom_snd, cartesianMarks_snd]
      exact C.prestable.section_eq a
  refine ⟨⟨Q.isoPullback, Q.isoPullback_hom_snd, hw⟩, ?_⟩
  exact (congrArg (· ≫ d) Q.isoPullback_hom_fst).trans hu

end WP.AlgebraicGeometry.MarkedCurves
