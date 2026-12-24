import Papers.WP.Proof.AlgebraicGeometry.ActualConstantAffineFieldSectionTests

/-! Integral affine charts detect the original sections of a constant scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D : Type} [Field K] [CommRing D] [Algebra K D] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K))

private abbrev base := Spec.algebraMap K D
private abbrev Y := pullback (base (K := K) (D := D)) q

/-- The actual Cartesian map associated to an original field test of the parameter algebra. -/
def actualConstantSchemeFieldTest (p : D →ₐ[K] K) : X ⟶ Y (D := D) q :=
  pullback.lift (q ≫ Spec.map (CommRingCat.ofHom p.toRingHom)) (𝟙 X) (by
    rw [Category.assoc, ← Spec.map_comp, Category.id_comp]
    have h : CommRingCat.ofHom (algebraMap K D) ≫ CommRingCat.ofHom p.toRingHom =
        𝟙 (CommRingCat.of K) := by
      ext k
      exact p.commutes k
    rw [h, Spec.map_id, Category.comp_id])

private theorem tests_comp_iso {S T : Scheme.{0}} {ι : Type*} {V : ι → Scheme.{0}}
    (p : ∀ j, V j ⟶ S) (hp : ActualSchemeSectionTests p) (e : S ≅ T) :
    ActualSchemeSectionTests (fun j => p j ≫ e.hom) := by
  intro U a ha
  let f := e.hom.app U
  have hm : f a = 0 := by
    apply hp
    intro j
    exact ha j
  have hi := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).1
  exact hi (hm.trans (map_zero _).symm)

set_option maxHeartbeats 1800000 in
-- Keep all three projections of the original affine chart base changes explicit.
/-- Field tests of the parameter algebra jointly detect actual sections on
all opens of the constant scheme whenever its original charts are integral. -/
theorem actualConstantSchemeFieldTest_sections (C : X.OpenCover)
    (A : C.I₀ → Type) [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)] [∀ j, Algebra K (A j)]
    (e : ∀ j, C.X j ≅ Spec (CommRingCat.of (A j)))
    (he : ∀ j, C.f j ≫ q = (e j).hom ≫ Spec.algebraMap K (A j))
    {ι : Type} (p : ι → D →ₐ[K] K) (hp : ∀ d, (∀ i, p i d = 0) → d = 0) :
    ActualSchemeSectionTests (fun i => actualConstantSchemeFieldTest q (p i)) := by
  let d₀ := pullback.fst (base (K := K) (D := D)) q
  let x₀ := pullback.snd (base (K := K) (D := D)) q
  let U := C.pullback₁ x₀
  have charts (j : C.I₀) : ∃ k : (∀ i : ι, Spec (CommRingCat.of (A j)) ⟶ U.X j),
      ActualSchemeSectionTests k ∧ ∀ i,
        k i ≫ U.f j = (e j).inv ≫ C.f j ≫ actualConstantSchemeFieldTest q (p i) := by
    let c := C.pullbackHom x₀ j
    let s := U.f j
    let t := Spec.algebraMap K (A j)
    have H : IsPullback (s ≫ d₀) c (base (K := K) (D := D)) (C.f j ≫ q) :=
      (IsPullback.of_hasPullback x₀ (C.f j)).paste_horiz (IsPullback.of_hasPullback _ _)
    have H' : IsPullback (s ≫ d₀) (c ≫ (e j).hom) (base (K := K) (D := D)) t := by
      refine H.of_iso (Iso.refl _) (Iso.refl _) (e j) (Iso.refl _) ?_ ?_ ?_ ?_
      · simp
      · simp
      · simp
      · simpa only [Iso.refl_hom, Category.comp_id] using he j
    let f := pullbackSpecIso K D (A j)
    let l := H'.isoPullback
    let k (i : ι) := actualConstantAffineFieldTest (A := A j) (p i) ≫ (l ≪≫ f).inv
    refine ⟨k, tests_comp_iso _ (actualConstantAffineFieldTest_sections p hp) (l ≪≫ f).symm, ?_⟩
    intro i
    apply pullback.hom_ext
    · have hfst : l.inv ≫ s ≫ d₀ = pullback.fst (base (K := K) (D := D)) t :=
        H'.isoPullback_inv_fst
      change (k i ≫ s) ≫ d₀ =
        ((e j).inv ≫ C.f j ≫ actualConstantSchemeFieldTest q (p i)) ≫ d₀
      have left : k i ≫ s ≫ d₀ = t ≫ Spec.map (CommRingCat.ofHom (p i).toRingHom) := by
        change (actualConstantAffineFieldTest (A := A j) (p i) ≫
          (pullbackSpecIso K D (A j)).inv ≫ l.inv) ≫ s ≫ d₀ = _
        rw [Category.assoc, Category.assoc, hfst, ← Category.assoc,
          actualConstantAffineFieldTest_pullback, pullback.lift_fst]
      rw [Category.assoc, left, Category.assoc, Category.assoc]
      change t ≫ Spec.map (CommRingCat.ofHom (p i).toRingHom) =
        (e j).inv ≫ C.f j ≫ (actualConstantSchemeFieldTest q (p i) ≫ d₀)
      dsimp only [d₀, actualConstantSchemeFieldTest]
      rw [pullback.lift_fst, reassoc_of% (he j),
        Iso.inv_hom_id_assoc]
    · have hc : s ≫ x₀ = c ≫ C.f j := (C.pullbackHom_map x₀ j).symm
      have hsnd : l.inv ≫ c ≫ (e j).hom = pullback.snd (base (K := K) (D := D)) t :=
        H'.isoPullback_inv_snd
      have hsnd' : l.inv ≫ c = pullback.snd (base (K := K) (D := D)) t ≫ (e j).inv := by
        apply (cancel_mono (e j).hom).mp
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hsnd
      change (k i ≫ s) ≫ x₀ =
        ((e j).inv ≫ C.f j ≫ actualConstantSchemeFieldTest q (p i)) ≫ x₀
      have left : k i ≫ s ≫ x₀ = 𝟙 _ ≫ (e j).inv ≫ C.f j := by
        change (actualConstantAffineFieldTest (A := A j) (p i) ≫
          (pullbackSpecIso K D (A j)).inv ≫ l.inv) ≫ s ≫ x₀ = _
        rw [Category.assoc, Category.assoc, hc, ← Category.assoc l.inv,
          hsnd', Category.assoc, ← Category.assoc, actualConstantAffineFieldTest_pullback,
          ← Category.assoc, pullback.lift_snd]
      rw [Category.assoc, left, Category.assoc (e j).inv, Category.assoc (C.f j)]
      change 𝟙 _ ≫ (e j).inv ≫ C.f j =
        (e j).inv ≫ C.f j ≫ (actualConstantSchemeFieldTest q (p i) ≫ x₀)
      dsimp only [x₀, actualConstantSchemeFieldTest]
      rw [pullback.lift_snd, Category.id_comp, Category.comp_id]
  choose k hk hk' using charts
  intro V a ha
  apply Scheme.OpenCover.ext_elem a 0 U
  intro j
  rw [map_zero]
  apply hk j
  intro i
  have hEval : ((e j).inv ≫ C.f j ≫ actualConstantSchemeFieldTest q (p i)).app V a = 0 := by
    let t := actualConstantSchemeFieldTest q (p i)
    change (e j).inv.app ((C.f j ≫ t) ⁻¹ᵁ V)
      ((C.f j).app (t ⁻¹ᵁ V) (t.app V a)) = 0
    have h : t.app V a = 0 := ha i
    rw [h, map_zero, map_zero]
  have hChart := (congrArg
    (fun f : Spec (CommRingCat.of (A j)) ⟶ Y (D := D) q => f.app V a = 0) (hk' j i)).mpr hEval
  exact hChart

end WP.AlgebraicGeometry.MarkedCurves
