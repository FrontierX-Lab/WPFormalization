import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCechIsomorphismDescent

/-! Relative three-marked rigidity supplies the entire compatibility of
arbitrary local trivializations along a faithfully flat original base map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X : Scheme.{0}} (K : Type) [Field K]
  (y : S ⟶ Spec (CommRingCat.of K)) (p : X ⟶ S) (s : Fin 3 → (S ⟶ X))
  (hs : ∀ i, s i ≫ p = 𝟙 S)

private abbrev P := WP.Geometry.NonzeroProjectiveLine.lineStructureMorphism K
private abbrev q := pullback.snd (P K) y
private abbrev t := originalRelativeMark K y
private abbrev ht := originalRelativeMark_ground K y

private def iteratedMarkedRestriction {S T X V : Scheme.{0}}
    (p : X ⟶ S) (s : Fin 3 → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (u : T ⟶ S) (v : V ⟶ T) (w : V ⟶ S) (h : v ≫ u = w) :
    MarkedFamilyIso (pullback.snd (pullback.snd p u) v) (pullback.snd p w)
      (cartesianMarks (pullback.snd p u) v (cartesianMarks p u s hs)
        (cartesianMarks_snd p u s hs))
      (cartesianMarks p w s hs) := by
  subst w
  refine ⟨iteratedPullbackIso p u v, iteratedPullbackIso_snd p u v, ?_⟩
  intro i
  apply pullback.hom_ext
  · simp only [Category.assoc, iteratedPullbackIso_fst,
      cartesianMarks_fst_assoc, cartesianMarks_fst]
  · simp only [Category.assoc, iteratedPullbackIso_snd, cartesianMarks_snd]

private theorem iteratedMarkedRestriction_fst {S T X V : Scheme.{0}}
    (p : X ⟶ S) (s : Fin 3 → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (u : T ⟶ S) (v : V ⟶ T) (w : V ⟶ S) (h : v ≫ u = w) :
    (iteratedMarkedRestriction p s hs u v w h).iso.hom ≫ pullback.fst p w =
      pullback.fst (pullback.snd p u) v ≫ pullback.fst p u := by
  subst w
  exact iteratedPullbackIso_fst p u v

/-- A three-marked local trivialization is automatically compatible on
the actual Čech overlap. -/
theorem actualTrinionMarkedIsomorphism_agreesOnBaseOverlap (u : T ⟶ S)
    (A : MarkedFamilyIso (pullback.snd p u) (pullback.snd (q K y) u)
      (cartesianMarks p u s hs) (cartesianMarks (q K y) u (t K y) (ht K y))) :
    agreesOnMarkedBaseOverlap p (q K y) u A.iso.hom := by
  let w := pullback.fst u u ≫ u
  let tr : ∀ (v : pullback u u ⟶ T), v ≫ u = w →
      MarkedFamilyIso (pullback.snd p w) (pullback.snd (q K y) w)
        (cartesianMarks p w s hs) (cartesianMarks (q K y) w (t K y) (ht K y)) :=
    fun v hv =>
      (iteratedMarkedRestriction p s hs u v w hv).symm.trans
        ((A.cartesian v (cartesianMarks_snd p u s hs)
          (cartesianMarks_snd (q K y) u (t K y) (ht K y))).trans
            (iteratedMarkedRestriction (q K y) (t K y) (ht K y) u v w hv))
  have htr (v : pullback u u ⟶ T) (hv : v ≫ u = w) :
      (tr v hv).iso.hom ≫ pullback.fst (q K y) w =
        (iteratedMarkedRestriction p s hs u v w hv).iso.inv ≫
          pullback.fst (pullback.snd p u) v ≫ A.iso.hom ≫ pullback.fst (q K y) u := by
    dsimp only [tr, MarkedFamilyIso.trans, MarkedFamilyIso.symm, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, iteratedMarkedRestriction_fst,
      MarkedFamilyIso.cartesian_hom_fst_assoc]
  have hLift (v : pullback u u ⟶ T) (hv : v ≫ u = w) :
      (iteratedMarkedRestriction p s hs u v w hv).iso.inv ≫ pullback.fst (pullback.snd p u) v =
        pullback.lift (pullback.fst p w) (pullback.snd p w ≫ v)
          (by rw [Category.assoc, hv, pullback.condition]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← iteratedMarkedRestriction_fst p s hs u v w hv,
        Iso.inv_hom_id_assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, pullback.lift_snd, ← Category.assoc]
      congr 1
      exact (iteratedMarkedRestriction p s hs u v w hv).symm.hom_over
  have hsub := originalRelativeMark_trivialization_subsingleton K (w ≫ y)
    (pullback.snd p w) (cartesianMarks p w s hs)
  let N := originalRelativeMark_baseChange K y w
  let v₁ := pullback.fst u u
  let v₂ := pullback.snd u u
  have hv₁ : v₁ ≫ u = w := rfl
  have hv₂ : v₂ ≫ u = w := (pullback.condition (f := u) (g := u)).symm
  have hh := hsub.allEq ((tr v₁ hv₁).trans N) ((tr v₂ hv₂).trans N)
  have htrEq : tr v₁ hv₁ = tr v₂ hv₂ := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply (cancel_mono N.iso.hom).mp
    exact congrArg (fun a => a.iso.hom) hh
  have h := congrArg (fun a => a.iso.hom ≫ pullback.fst (q K y) w) htrEq
  rw [htr, htr, ← Category.assoc _ _ (A.iso.hom ≫ _), hLift,
    ← Category.assoc _ _ (A.iso.hom ≫ _), hLift] at h
  exact h

/-- Existence over a faithfully flat locally finitely presented base
change yields the unique global marked trivialization. -/
theorem actualTrinionMarkedIsomorphism_descend_fppf (u : T ⟶ S)
    [Flat u] [Surjective u] [LocallyOfFinitePresentation u]
    (A : MarkedFamilyIso (pullback.snd p u) (pullback.snd (q K y) u)
      (cartesianMarks p u s hs) (cartesianMarks (q K y) u (t K y) (ht K y))) :
    ∃! a : MarkedFamilyIso p (q K y) s (t K y), a.cartesian u hs (ht K y) = A :=
  markedFamilyIso_descend_fppf u p (q K y) s (t K y) hs (ht K y) A
    ((agreesOnMarkedBaseOverlap_iff p (q K y) u A.iso.hom).mp
      (actualTrinionMarkedIsomorphism_agreesOnBaseOverlap K y p s hs u A))

/-- The actual three-marked trivialization also descends along every
quasi-compact faithfully flat cover. -/
theorem actualTrinionMarkedIsomorphism_descend_fpqc (u : T ⟶ S)
    [Flat u] [Surjective u] [QuasiCompact u]
    (A : MarkedFamilyIso (pullback.snd p u) (pullback.snd (q K y) u)
      (cartesianMarks p u s hs) (cartesianMarks (q K y) u (t K y) (ht K y))) :
    ∃! a : MarkedFamilyIso p (q K y) s (t K y), a.cartesian u hs (ht K y) = A :=
  markedFamilyIso_descend_fpqc u p (q K y) s (t K y) hs (ht K y) A
    ((agreesOnMarkedBaseOverlap_iff p (q K y) u A.iso.hom).mp
      (actualTrinionMarkedIsomorphism_agreesOnBaseOverlap K y p s hs u A))

end WP.AlgebraicGeometry.MarkedCurves
