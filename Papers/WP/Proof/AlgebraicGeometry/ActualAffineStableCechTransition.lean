import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechSchemeOverlap
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedSplitDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedScalarPullbackComposition

/-! The original marked Čech transition on the pullback of the cover
is transported to the actual affine tensor-spectrum overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section Bridge

variable {T U V : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily T g n)
  (f : U ⟶ T) (k : V ⟶ U) (l : V ⟶ T) (h : k ≫ f = l)

private abbrev q := F.prestable.projection

private def stableOverlapBridge :
    cartesianStableFamily F l ≅ cartesianStableFamily (cartesianStableFamily F f) k :=
  eqToIso (congrArg (cartesianStableFamily F) h.symm) ≪≫
    ((cartesianStableFamilyComposition f k).app F).symm

private theorem stableOverlapBridge_inv_fst :
    (stableOverlapBridge F f k l h).inv.iso.hom ≫ pullback.fst (q F) l =
      pullback.fst (pullback.snd (q F) f) k ≫ pullback.fst (q F) f := by
  subst l
  have hh : (stableOverlapBridge F f k (k ≫ f) rfl).inv.iso.hom =
      (iteratedPullbackIso (q F) f k).hom ≫ 𝟙 _ := rfl
  rw [hh, Category.comp_id, iteratedPullbackIso_fst]

set_option maxHeartbeats 400000 in
-- Comparing the assembled Cartesian schemes unfolds two ordered marking pullbacks.
private theorem stableOverlapBridge_fst :
    (stableOverlapBridge F f k l h).hom.iso.hom ≫
      pullback.fst (pullback.snd (q F) f) k ≫ pullback.fst (q F) f = pullback.fst (q F) l := by
  subst l
  have hh : (stableOverlapBridge F f k (k ≫ f) rfl).hom.iso.hom =
      𝟙 _ ≫ (iteratedPullbackIso (q F) f k).inv := rfl
  rw [hh, Category.id_comp, ← iteratedPullbackIso_fst (q F) f k, Iso.inv_hom_id_assoc]

private theorem stableOverlapBridge_snd :
    (stableOverlapBridge F f k l h).hom.iso.hom ≫
      pullback.fst (pullback.snd (q F) f) k ≫ pullback.snd (q F) f =
    pullback.snd (q F) l ≫ k := by
  have hb := (stableOverlapBridge F f k l h).hom.hom_over
  change (stableOverlapBridge F f k l h).hom.iso.hom ≫
    pullback.snd (pullback.snd (q F) f) k = pullback.snd (q F) l at hb
  rw [pullback.condition, ← Category.assoc, hb]

/-- Compare the direct original marked pullback with the iterated original marked pullback. -/
abbrev cartesianStableFamilyDirectToIterated :
    cartesianStableFamily F l ≅ cartesianStableFamily (cartesianStableFamily F f) k :=
  stableOverlapBridge F f k l h

/-- The inverse direct-to-iterated comparison has the composite of the
original first pullback projections. -/
theorem cartesianStableFamilyDirectToIterated_inv_fst :
    (cartesianStableFamilyDirectToIterated F f k l h).inv.iso.hom ≫ pullback.fst (q F) l =
      pullback.fst (pullback.snd (q F) f) k ≫ pullback.fst (q F) f :=
  stableOverlapBridge_inv_fst F f k l h

end Bridge

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

private abbrev u := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev t := affineOverlap_isPullback R S
private abbrev l := affineOverlapLeft R S
private abbrev r := affineOverlapRight R S
private abbrev e := (t (R := R) (S := S)).isoPullback
private abbrev fst := pullback.fst (u (R := R) (S := S)) (u (R := R) (S := S))
private abbrev snd := pullback.snd (u (R := R) (S := S)) (u (R := R) (S := S))

variable (a : cartesianStableFamily F (fst (R := R) (S := S)) ≅
  cartesianStableFamily F (snd (R := R) (S := S)))

private abbrev leftBridge := stableOverlapBridge F (fst (R := R) (S := S))
  (e (R := R) (S := S)).hom (l (R := R) (S := S)) (t (R := R) (S := S)).isoPullback_hom_fst
private abbrev rightBridge := stableOverlapBridge F (snd (R := R) (S := S))
  (e (R := R) (S := S)).hom (r (R := R) (S := S)) (t (R := R) (S := S)).isoPullback_hom_snd

/-- The affine tensor chart carries the same actual marked overlap transition. -/
def actualAffineStableCechTransition :
    cartesianStableFamily F (l (R := R) (S := S)) ≅ cartesianStableFamily F (r (R := R) (S := S)) :=
  leftBridge (R := R) F ≪≫ (cartesianStableFamilyFunctor (e (R := R) (S := S)).hom).mapIso a ≪≫
    (rightBridge (R := R) F).symm

set_option maxHeartbeats 700000 in
-- The comparison elaborates three assembled Cartesian marked family morphisms.
/-- The affine pair chart reads the original total-space transition on every actual test scheme. -/
theorem actualAffineStableCechTransition_total {V : Scheme.{0}}
    (w : V ⟶ Spec (CommRingCat.of (S ⊗[R] S))) (x : V ⟶ F.prestable.curve)
    (hx : x ≫ F.prestable.projection = w ≫ l (R := R) (S := S)) :
    let A := actualAffineStableCechTransition F a
    pullback.lift x w hx ≫ A.hom.iso.hom ≫
      pullback.fst F.prestable.projection (r (R := R) (S := S)) =
      stableMarkedCechTransport (u (R := R) (S := S)) F a
        (w ≫ (e (R := R) (S := S)).hom) x
        (by rw [Category.assoc, (t (R := R) (S := S)).isoPullback_hom_fst]; exact hx) := by
  dsimp only
  let q := F.prestable.projection
  let L := leftBridge (R := R) F
  let N := rightBridge (R := R) F
  let k := (e (R := R) (S := S)).hom
  let f := fst (R := R) (S := S)
  let b := snd (R := R) (S := S)
  let j : pullback q (l (R := R) (S := S)) ⟶ pullback (pullback.snd q f) k := L.hom.iso.hom
  have hL : (pullback.lift x w hx ≫ j) ≫ pullback.fst (pullback.snd q f) k =
      pullback.lift x (w ≫ k) (by
        rw [Category.assoc, (t (R := R) (S := S)).isoPullback_hom_fst]; exact hx) := by
    change (pullback.lift x w hx ≫ L.hom.iso.hom) ≫ _ = _
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, stableOverlapBridge_fst, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, stableOverlapBridge_snd, ← Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
  have hN : N.symm.hom.iso.hom ≫ pullback.fst q (r (R := R) (S := S)) =
      pullback.fst (pullback.snd q b) k ≫ pullback.fst q b :=
    stableOverlapBridge_inv_fst F b k (r (R := R) (S := S))
      (t (R := R) (S := S)).isoPullback_hom_snd
  have ha := MarkedFamilyIso.cartesian_hom_fst a.hom k
    (cartesianStableFamily F f).prestable.section_eq
    (cartesianStableFamily F b).prestable.section_eq
  change ((cartesianStableFamilyFunctor k).map a.hom).iso.hom ≫ pullback.fst (pullback.snd q b) k =
    pullback.fst (pullback.snd q f) k ≫ a.hom.iso.hom at ha
  change pullback.lift x w hx ≫ j ≫
    ((cartesianStableFamilyFunctor k).map a.hom).iso.hom ≫
      N.symm.hom.iso.hom ≫ pullback.fst q (r (R := R) (S := S)) = _
  unfold stableMarkedCechTransport
  rw [hN, ← Category.assoc ((cartesianStableFamilyFunctor k).map a.hom).iso.hom, ha,
    Category.assoc]
  simpa only [Category.assoc] using
    congrArg (fun y : V ⟶ pullback q f => y ≫ a.hom.iso.hom ≫ pullback.fst q b) hL

/-- The original geometric cocycle gives the identity on the actual affine diagonal. -/
theorem actualAffineStableCechTransition_diagonal_total
    (h : StableMarkedCechCocycle (u (R := R) (S := S)) F a) {V : Scheme.{0}}
    (w : V ⟶ Spec (CommRingCat.of S)) (x : V ⟶ F.prestable.curve)
    (hx : x ≫ F.prestable.projection = (w ≫ affineOverlapDiagonal R S) ≫ l (R := R) (S := S)) :
    pullback.lift x (w ≫ affineOverlapDiagonal R S) hx ≫
      (actualAffineStableCechTransition F a).hom.iso.hom ≫
        pullback.fst F.prestable.projection (r (R := R) (S := S)) = x := by
  rw [actualAffineStableCechTransition_total F a]
  apply stableMarkedCechTransport_diagonal _ F a h
  change ((w ≫ affineOverlapDiagonal R S) ≫ (e (R := R) (S := S)).hom) ≫ fst =
    ((w ≫ affineOverlapDiagonal R S) ≫ (e (R := R) (S := S)).hom) ≫ snd
  simp only [Category.assoc, (t (R := R) (S := S)).isoPullback_hom_fst,
    (t (R := R) (S := S)).isoPullback_hom_snd, affineOverlapDiagonal_left,
    affineOverlapDiagonal_right]


/-- Transport on the actual affine pair chart with values in the original total space. -/
def actualAffineStableCechTransport {V : Scheme.{0}}
    (w : V ⟶ Spec (CommRingCat.of (S ⊗[R] S))) (x : V ⟶ F.prestable.curve)
    (hx : x ≫ F.prestable.projection = w ≫ l (R := R) (S := S)) :
    V ⟶ F.prestable.curve :=
  pullback.lift x w hx ≫ (actualAffineStableCechTransition F a).hom.iso.hom ≫
    pullback.fst F.prestable.projection (r (R := R) (S := S))

/-- Transport on the pair chart lies over its original right leg. -/
theorem actualAffineStableCechTransport_over {V : Scheme.{0}}
    (w : V ⟶ Spec (CommRingCat.of (S ⊗[R] S))) (x : V ⟶ F.prestable.curve)
    (hx : x ≫ F.prestable.projection = w ≫ l (R := R) (S := S)) :
    actualAffineStableCechTransport F a w x hx ≫ F.prestable.projection =
      w ≫ r (R := R) (S := S) := by
  have h := (actualAffineStableCechTransition F a).hom.hom_over
  change (actualAffineStableCechTransition F a).hom.iso.hom ≫
      pullback.snd F.prestable.projection (r (R := R) (S := S)) =
    pullback.snd F.prestable.projection (l (R := R) (S := S)) at h
  unfold actualAffineStableCechTransport
  rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc
    (actualAffineStableCechTransition F a).hom.iso.hom, h, ← Category.assoc, pullback.lift_snd]

/-- The affine tensor charts satisfy the original triangle equation on every actual test scheme. -/
theorem actualAffineStableCechTransport_triangle
    (h : StableMarkedCechCocycle (u (R := R) (S := S)) F a) {V : Scheme.{0}}
    (w₀₁ w₁₂ w₀₂ : V ⟶ Spec (CommRingCat.of (S ⊗[R] S)))
    (h₁ : w₀₁ ≫ r (R := R) (S := S) = w₁₂ ≫ l (R := R) (S := S))
    (h₂ : w₁₂ ≫ r (R := R) (S := S) = w₀₂ ≫ r (R := R) (S := S))
    (h₀ : w₀₁ ≫ l (R := R) (S := S) = w₀₂ ≫ l (R := R) (S := S))
    (x : V ⟶ F.prestable.curve) (hx : x ≫ F.prestable.projection = w₀₁ ≫ l (R := R) (S := S)) :
    let y := actualAffineStableCechTransport F a w₀₁ x hx
    actualAffineStableCechTransport F a w₁₂ y
        ((actualAffineStableCechTransport_over F a w₀₁ x hx).trans h₁) =
      actualAffineStableCechTransport F a w₀₂ x (hx.trans h₀) := by
  let i := (e (R := R) (S := S)).hom
  have hl : i ≫ fst (R := R) (S := S) = l (R := R) (S := S) :=
    (t (R := R) (S := S)).isoPullback_hom_fst
  have hr : i ≫ snd (R := R) (S := S) = r (R := R) (S := S) :=
    (t (R := R) (S := S)).isoPullback_hom_snd
  have H := stableMarkedCechTransport_triangle _ F a h (w₀₁ ≫ i) (w₁₂ ≫ i) (w₀₂ ≫ i)
    (by simpa only [Category.assoc, hl, hr] using h₁)
    (by simpa only [Category.assoc, hr] using h₂)
    (by simpa only [Category.assoc, hl] using h₀)
    x (by simpa only [Category.assoc, hl] using hx)
  dsimp only
  simp only [actualAffineStableCechTransport, actualAffineStableCechTransition_total]
  exact H

section Restriction

variable {V : Scheme.{0}} (w : V ⟶ Spec (CommRingCat.of (S ⊗[R] S)))
  (f₀ f₁ : V ⟶ Spec (CommRingCat.of S))
  (h₀ : w ≫ l (R := R) (S := S) = f₀) (h₁ : w ≫ r (R := R) (S := S) = f₁)

/-- Express the actual pair transition on a test base in the direct Cartesian
families over the original base factors. -/
def actualAffineStableCechRestriction :
    cartesianStableFamily F f₀ ≅ cartesianStableFamily F f₁ :=
  stableOverlapBridge F (l (R := R) (S := S)) w f₀ h₀ ≪≫
    (cartesianStableFamilyFunctor w).mapIso (actualAffineStableCechTransition F a) ≪≫
    (stableOverlapBridge F (r (R := R) (S := S)) w f₁ h₁).symm

set_option maxHeartbeats 700000 in
-- The expressions use both direct and iterated genuine marked pullbacks.
/-- The restricted actual marked family's map reads the same geometric transport. -/
theorem actualAffineStableCechRestriction_total {W : Scheme.{0}}
    (s : W ⟶ V) (x : W ⟶ F.prestable.curve) (hx : x ≫ F.prestable.projection = s ≫ f₀) :
    pullback.lift x s hx ≫ (actualAffineStableCechRestriction F a w f₀ f₁ h₀ h₁).hom.iso.hom ≫
        pullback.fst F.prestable.projection f₁ =
      actualAffineStableCechTransport F a (s ≫ w) x
        (by simpa only [Category.assoc, h₀] using hx) := by
  let q := F.prestable.projection
  let l₀ := l (R := R) (S := S)
  let l₁ := r (R := R) (S := S)
  let t := actualAffineStableCechTransition F a
  let j : pullback q f₀ ⟶ pullback (pullback.snd q l₀) w :=
    (stableOverlapBridge F l₀ w f₀ h₀).hom.iso.hom
  let k : pullback (pullback.snd q l₁) w ⟶ pullback q f₁ :=
    (stableOverlapBridge F l₁ w f₁ h₁).inv.iso.hom
  have hj : (pullback.lift x s hx ≫ j) ≫ pullback.fst (pullback.snd q l₀) w =
      pullback.lift x (s ≫ w) (by simpa only [Category.assoc, l₀, h₀] using hx) := by
    change (pullback.lift x s hx ≫ (stableOverlapBridge F l₀ w f₀ h₀).hom.iso.hom) ≫ _ = _
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, stableOverlapBridge_fst, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, stableOverlapBridge_snd, ← Category.assoc,
        pullback.lift_snd, pullback.lift_snd]
  have hk : k ≫ pullback.fst q f₁ =
      pullback.fst (pullback.snd q l₁) w ≫ pullback.fst q l₁ :=
    stableOverlapBridge_inv_fst F l₁ w f₁ h₁
  have ht := MarkedFamilyIso.cartesian_hom_fst t.hom w
    (cartesianStableFamily F l₀).prestable.section_eq
    (cartesianStableFamily F l₁).prestable.section_eq
  change ((cartesianStableFamilyFunctor w).map t.hom).iso.hom ≫ pullback.fst (pullback.snd q l₁) w =
    pullback.fst (pullback.snd q l₀) w ≫ t.hom.iso.hom at ht
  change pullback.lift x s hx ≫ j ≫ ((cartesianStableFamilyFunctor w).map t.hom).iso.hom ≫
    k ≫ pullback.fst q f₁ = _
  unfold actualAffineStableCechTransport
  rw [hk, ← Category.assoc ((cartesianStableFamilyFunctor w).map t.hom).iso.hom, ht, Category.assoc]
  simpa only [Category.assoc] using
    congrArg (fun y : W ⟶ pullback q l₀ => y ≫ t.hom.iso.hom ≫ pullback.fst q l₁) hj

/-- The original affine restriction recovers the original iterated
pullback of the pair transition after the two marked associators. -/
theorem actualAffineStableCechRestriction_cartesian_comp :
    actualAffineStableCechRestriction F a w f₀ f₁ h₀ h₁ ≪≫
        cartesianStableFamilyDirectToIterated F (r (R := R) (S := S)) w f₁ h₁ =
      cartesianStableFamilyDirectToIterated F (l (R := R) (S := S)) w f₀ h₀ ≪≫
        (cartesianStableFamilyFunctor w).mapIso (actualAffineStableCechTransition F a) := by
  unfold actualAffineStableCechRestriction
  simp only [cartesianStableFamilyDirectToIterated, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]

end Restriction

section AffineScalarTower

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of A)) g n)

private abbrev baseMap (K L : Type) [CommRing K] [CommRing L] [Algebra K L] :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The actual family bridge used by the affine Čech restriction is the
same marked associator as the original scalar-change line comparison. -/
theorem cartesianStableFamilyDirectToIterated_inv_eq_scalarPullbackCompIso
    (h : baseMap B C ≫ baseMap A B = baseMap A C) :
    (cartesianStableFamilyDirectToIterated F (baseMap A B) (baseMap B C) (baseMap A C) h).inv =
      actualMarkedScalarPullbackCompIso (S := B) (T := C)
        F.prestable.projection F.prestable.marks F.prestable.section_eq := by
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · exact (cartesianStableFamilyDirectToIterated_inv_fst F _ _ _ h).trans
      (actualAffineScalarPullbackCompIso_fst (S := B) (T := C) F.prestable.projection).symm
  · exact ((cartesianStableFamilyDirectToIterated F _ _ _ h).inv.hom_over).trans
      (actualMarkedScalarPullbackCompIso (S := B) (T := C)
        F.prestable.projection F.prestable.marks F.prestable.section_eq).hom_over.symm

end AffineScalarTower

end WP.AlgebraicGeometry.MarkedCurves
