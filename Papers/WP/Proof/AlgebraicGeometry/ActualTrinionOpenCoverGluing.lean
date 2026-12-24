import Papers.WP.Proof.AlgebraicGeometry.StableMarkedOpenDescent
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Rigidity gives the full compatibility of actual marked trinion
trivializations over an open cover of the given base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

section Transport

variable {S T X Y V : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (q : Y ⟶ S) (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    (hs : ∀ k, s k ≫ p = 𝟙 S) (ht : ∀ k, t k ≫ q = 𝟙 S)
    (u : T ⟶ S) (v : V ⟶ T) (w : V ⟶ S) (h : v ≫ u = w)
    (a : MarkedFamilyIso (pullback.snd p u) (pullback.snd q u)
      (cartesianMarks p u s hs) (cartesianMarks q u t ht))

private def markIteratedEquiv (p : X ⟶ S) (s : Fin n → (S ⟶ X)) (hs : ∀ k, s k ≫ p = 𝟙 S)
    (u : T ⟶ S) (v : V ⟶ T) (w : V ⟶ S) (h : v ≫ u = w) :
    MarkedFamilyIso (pullback.snd (pullback.snd p u) v) (pullback.snd p w)
      (cartesianMarks (pullback.snd p u) v (cartesianMarks p u s hs) (cartesianMarks_snd p u s hs))
      (cartesianMarks p w s hs) := by
  subst w
  exact iteratedCartesianMarkedIso p u v s hs

private theorem markIteratedEquiv_fst (p : X ⟶ S) (s : Fin n → (S ⟶ X))
    (hs : ∀ k, s k ≫ p = 𝟙 S) (u : T ⟶ S) (v : V ⟶ T) (w : V ⟶ S) (h : v ≫ u = w) :
    (markIteratedEquiv p s hs u v w h).iso.hom ≫ pullback.fst p w =
      pullback.fst (pullback.snd p u) v ≫ pullback.fst p u := by
  subst w
  exact iteratedPullbackIso_fst p u v

private def extendChart : MarkedFamilyIso (pullback.snd p w) (pullback.snd q w)
    (cartesianMarks p w s hs) (cartesianMarks q w t ht) :=
  (markIteratedEquiv p s hs u v w h).symm.trans
    ((a.cartesian v (cartesianMarks_snd p u s hs) (cartesianMarks_snd q u t ht)).trans
      (markIteratedEquiv q t ht u v w h))

private theorem extendChart_on_chart (x : V ⟶ pullback p u) (hx : x ≫ pullback.snd p u = v) :
    pullback.lift (x ≫ pullback.fst p u) (𝟙 V) (by rw [Category.assoc, pullback.condition,
        ← Category.assoc, hx, h, Category.id_comp]) ≫
        (extendChart p q s t hs ht u v w h a).iso.hom ≫ pullback.fst q w =
      x ≫ a.iso.hom ≫ pullback.fst q u := by
  let b := markIteratedEquiv p s hs u v w h
  let x' : V ⟶ pullback p w :=
    pullback.lift (x ≫ pullback.fst p u) (𝟙 V) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hx, h, Category.id_comp])
  have hi : x' ≫ b.iso.inv ≫ pullback.fst (pullback.snd p u) v = x := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← markIteratedEquiv_fst p s hs u v w h,
        Iso.inv_hom_id_assoc]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc b.iso.inv]
      have hb := b.symm.hom_over
      change b.iso.inv ≫ pullback.snd (pullback.snd p u) v = pullback.snd p w at hb
      rw [hb, ← Category.assoc]
      simpa only [x', pullback.lift_snd, Category.id_comp] using hx.symm
  have hf : (extendChart p q s t hs ht u v w h a).iso.hom ≫ pullback.fst q w =
      b.iso.inv ≫ pullback.fst (pullback.snd p u) v ≫ a.iso.hom ≫ pullback.fst q u := by
    dsimp only [extendChart, MarkedFamilyIso.trans, MarkedFamilyIso.symm, Iso.trans_hom,
      Iso.symm_hom]
    simp only [b, Category.assoc, markIteratedEquiv_fst, MarkedFamilyIso.cartesian_hom_fst_assoc]
  change x' ≫ (extendChart p q s t hs ht u v w h a).iso.hom ≫ pullback.fst q w = _
  rw [hf]
  simpa only [Category.assoc] using congrArg (· ≫ a.iso.hom ≫ pullback.fst q u) hi

end Transport

section Glue

variable {S X Y T U W : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (q : Y ⟶ S) (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    (hs : ∀ k, s k ≫ p = 𝟙 S) (ht : ∀ k, t k ≫ q = 𝟙 S)

private theorem chartComparisons_agree (u : T ⟶ S) (v : U ⟶ S)
    (a : MarkedFamilyIso (pullback.snd p u) (pullback.snd q u)
      (cartesianMarks p u s hs) (cartesianMarks q u t ht))
    (b : MarkedFamilyIso (pullback.snd p v) (pullback.snd q v)
      (cartesianMarks p v s hs) (cartesianMarks q v t ht))
    (x : W ⟶ pullback p u) (y : W ⟶ pullback p v)
    (hxy : x ≫ pullback.fst p u = y ≫ pullback.fst p v)
    (rigid : ∀ f : W ⟶ S, Subsingleton (MarkedFamilyIso (pullback.snd p f) (pullback.snd q f)
      (cartesianMarks p f s hs) (cartesianMarks q f t ht))) :
    x ≫ a.iso.hom ≫ pullback.fst q u = y ≫ b.iso.hom ≫ pullback.fst q v := by
  let ux := x ≫ pullback.snd p u
  let vy := y ≫ pullback.snd p v
  let w := (x ≫ pullback.fst p u) ≫ p
  have hx : ux ≫ u = w := by
    dsimp only [ux, w]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hy : vy ≫ v = w := by
    dsimp only [vy, w]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hxy]
  let a' := extendChart p q s t hs ht u ux w hx a
  let b' := extendChart p q s t hs ht v vy w hy b
  have he : a' = b' := (rigid w).allEq a' b'
  have h₁ := extendChart_on_chart p q s t hs ht u ux w hx a x rfl
  have h₂ := extendChart_on_chart p q s t hs ht v vy w hy b y rfl
  let x' : W ⟶ pullback p w := pullback.lift (x ≫ pullback.fst p u) (𝟙 W) (by simp [w])
  let y' : W ⟶ pullback p w :=
    pullback.lift (y ≫ pullback.fst p v) (𝟙 W) (by simp only [← hxy, Category.id_comp, w])
  have hz : x' = y' := by
    apply pullback.hom_ext
    · simpa only [x', y', pullback.lift_fst] using hxy
    · simp only [x', y', pullback.lift_snd]
  change x' ≫ a'.iso.hom ≫ pullback.fst q w = _ at h₁
  change y' ≫ b'.iso.hom ≫ pullback.fst q w = _ at h₂
  rw [he, hz, h₂] at h₁
  exact h₁.symm

end Glue

section Trinion

variable {S X : Scheme.{0}} (K : Type) [Field K]
    (y : S ⟶ Spec (CommRingCat.of K)) (p : X ⟶ S) (s : Fin 3 → (S ⟶ X))
    (hs : ∀ i, s i ≫ p = 𝟙 S)

private abbrev P := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
private abbrev q := pullback.snd (P K) y
private abbrev t := originalRelativeMark K y
private abbrev ht := originalRelativeMark_ground K y

private theorem relativeTrinion_baseChange_rigid {V : Scheme.{0}} (v : V ⟶ S) :
    Subsingleton (MarkedFamilyIso (pullback.snd p v) (pullback.snd (q K y) v)
      (cartesianMarks p v s hs) (cartesianMarks (q K y) v (t K y) (ht K y))) := by
  let N := originalRelativeMark_baseChange K y v
  have e := originalRelativeMark_trivialization_subsingleton K (v ≫ y)
    (pullback.snd p v) (cartesianMarks p v s hs)
  refine ⟨fun a b => ?_⟩
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_mono N.iso.hom).mp
  exact congrArg (fun c => c.iso.hom) (e.allEq (a.trans N) (b.trans N))

/-- Any original three-marked trivializations over an open cover glue to
the unique original marked isomorphism, using relative three-point rigidity. -/
theorem actualTrinionMarkedIsomorphism_glue_openCover (U : S.OpenCover)
    (A : ∀ i : U.I₀, MarkedFamilyIso (pullback.snd p (U.f i)) (pullback.snd (q K y) (U.f i))
      (cartesianMarks p (U.f i) s hs) (cartesianMarks (q K y) (U.f i) (t K y) (ht K y))) :
    ∃! a : MarkedFamilyIso p (q K y) s (t K y),
      ∀ i, a.cartesian (U.f i) hs (ht K y) = A i := by
  apply markedFamilyIso_glue_openCover U p (q K y) s (t K y) hs (ht K y) A
  · intro i j
    exact chartComparisons_agree p (q K y) s (t K y) hs (ht K y) (U.f i) (U.f j)
      (A i) (A j) (pullback.fst _ _) (pullback.snd _ _) pullback.condition
      (relativeTrinion_baseChange_rigid K y p s hs)
  · intro i j
    exact chartComparisons_agree (q K y) p (t K y) s (ht K y) hs (U.f i) (U.f j)
      (A i).symm (A j).symm (pullback.fst _ _) (pullback.snd _ _) pullback.condition
      (fun v => ⟨fun a b => by
        apply MarkedFamilyIso.ext_iso
        exact congrArg (fun c => c.iso.symm) ((relativeTrinion_baseChange_rigid K y p s hs v).allEq
          a.symm b.symm)⟩)

end Trinion

end WP.AlgebraicGeometry.MarkedCurves
