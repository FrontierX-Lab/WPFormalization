import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Original marked-family isomorphisms descend through an actual
faithfully flat cover. The proof uses the actual overlap pullbacks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem coequalizes_of_agrees_on_pullback
    {A B C : Scheme.{0}} (c : A ⟶ B) (e : A ⟶ C)
    (h : pullback.fst c c ≫ e = pullback.snd c c ≫ e)
    {D : Scheme.{0}} (u v : D ⟶ A) (he : u ≫ c = v ≫ c) : u ≫ e = v ≫ e := by
  have hh := congrArg (fun p : pullback c c ⟶ C => pullback.lift u v he ≫ p) h
  simpa only [← Category.assoc,pullback.lift_fst,pullback.lift_snd] using hh

variable {S T X Y : Scheme.{0}} {n : ℕ}

set_option maxHeartbeats 1000000 in
-- Descending both inverse morphisms compares several iterated pullback projections.
private theorem markedFamilyIso_descend_of_effectiveEpis
    (u : T ⟶ S) (p : X ⟶ S) (q : Y ⟶ S) [EffectiveEpi u]
    [EffectiveEpi (pullback.fst p u)] [EffectiveEpi (pullback.fst q u)]
    (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S)
    (A : MarkedFamilyIso (pullback.snd p u) (pullback.snd q u)
      (cartesianMarks p u s hs) (cartesianMarks q u t ht))
    (hA : pullback.fst (pullback.fst p u) (pullback.fst p u) ≫ A.iso.hom ≫ pullback.fst q u =
      pullback.snd (pullback.fst p u) (pullback.fst p u) ≫ A.iso.hom ≫ pullback.fst q u) :
    ∃! a : MarkedFamilyIso p q s t, a.cartesian u hs ht = A := by
  let x := pullback.fst p u
  let y := pullback.fst q u
  let forward := A.iso.hom ≫ y
  let backward := A.iso.inv ≫ x
  have hInverse : ∀ {D : Scheme.{0}} (l m : D ⟶ pullback q u),
      l ≫ y = m ≫ y → l ≫ backward = m ≫ backward := by
    intro D l m h
    have hInvOver : A.iso.inv ≫ pullback.snd p u = pullback.snd q u := A.symm.hom_over
    have hFactor : (l ≫ A.iso.inv ≫ x) ≫ p = (l ≫ y) ≫ q := by
      simp only [Category.assoc,x,y,pullback.condition]
      rw [← Category.assoc A.iso.inv,hInvOver]
    have hw : (l ≫ A.iso.inv ≫ x) ≫ p = (m ≫ pullback.snd q u) ≫ u := by
      rw [hFactor,h,Category.assoc,Category.assoc,pullback.condition]
    let w : D ⟶ pullback p u := pullback.lift (l ≫ A.iso.inv ≫ x) (m ≫ pullback.snd q u) hw
    have hLft : w ≫ x = l ≫ A.iso.inv ≫ x := pullback.lift_fst _ _ _
    have hRgt : w ≫ pullback.snd p u = m ≫ pullback.snd q u := pullback.lift_snd _ _ _
    have he := coequalizes_of_agrees_on_pullback x forward hA (l ≫ A.iso.inv) w
      (by rw [Category.assoc,hLft])
    have hProj : (w ≫ A.iso.hom) ≫ y = m ≫ y := by
      rw [Category.assoc,← he]
      simp only [forward,Category.assoc,A.iso.inv_hom_id_assoc,h]
    have hMap : w ≫ A.iso.hom = m := by
      apply pullback.hom_ext
      · exact hProj
      · rw [Category.assoc,A.hom_over,hRgt]
    have hWi : w = m ≫ A.iso.inv := by rw [← hMap,Category.assoc,A.iso.hom_inv_id,Category.comp_id]
    change l ≫ A.iso.inv ≫ x = m ≫ A.iso.inv ≫ x
    rw [← hLft,hWi,Category.assoc]
  let : EffectiveEpi x := inferInstanceAs (EffectiveEpi (pullback.fst p u))
  let : EffectiveEpi y := inferInstanceAs (EffectiveEpi (pullback.fst q u))
  let H : X ⟶ Y := EffectiveEpi.desc x forward (fun a b h =>
    coequalizes_of_agrees_on_pullback x forward hA a b h)
  let I : Y ⟶ X := EffectiveEpi.desc y backward hInverse
  have hH : x ≫ H = forward := EffectiveEpi.fac x forward _
  have hI : y ≫ I = backward := EffectiveEpi.fac y backward _
  let a : MarkedFamilyIso p q s t := {
    iso := {
      hom := H
      inv := I
      hom_inv_id := by
        apply (cancel_epi x).mp
        rw [← Category.assoc,hH]
        dsimp only [forward]
        rw [Category.assoc,hI]
        dsimp only [backward]
        rw [← Category.assoc,A.iso.hom_inv_id,Category.id_comp,Category.comp_id]
      inv_hom_id := by
        apply (cancel_epi y).mp
        rw [← Category.assoc,hI]
        dsimp only [backward]
        rw [Category.assoc,hH]
        dsimp only [forward]
        rw [← Category.assoc,A.iso.inv_hom_id,Category.id_comp,Category.comp_id]
    }
    hom_over := by
      apply (cancel_epi x).mp
      rw [← Category.assoc,hH]
      change (A.iso.hom ≫ pullback.fst q u) ≫ q = pullback.fst p u ≫ p
      rw [Category.assoc,pullback.condition,← Category.assoc,A.hom_over,pullback.condition]
    marks j := by
      apply (cancel_epi u).mp
      change u ≫ (s j ≫ H) = u ≫ t j
      rw [← Category.assoc,← cartesianMarks_fst p u s hs j]
      change (cartesianMarks p u s hs j ≫ x) ≫ H = _
      rw [Category.assoc,hH]
      dsimp only [forward,y]
      rw [← Category.assoc,A.marks,cartesianMarks_fst]
  }
  refine ⟨a, ?_, fun b hb => ?_⟩
  · apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply pullback.hom_ext
    · rw [MarkedFamilyIso.cartesian_hom_fst]
      exact hH
    · exact (MarkedFamilyIso.hom_over _).trans A.hom_over.symm
  · apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply (cancel_epi x).mp
    change pullback.fst p u ≫ b.iso.hom = x ≫ H
    rw [hH,← MarkedFamilyIso.cartesian_hom_fst b u hs ht]
    exact congrArg (fun z => z.iso.hom ≫ pullback.fst q u) hb

/-- The total-space isomorphism and every marked section descend along the
actual faithfully flat, locally finitely presented base morphism. -/
theorem markedFamilyIso_descend_fppf
    (u : T ⟶ S) [Flat u] [Surjective u] [LocallyOfFinitePresentation u]
    (p : X ⟶ S) (q : Y ⟶ S)
    (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S)
    (A : MarkedFamilyIso (pullback.snd p u) (pullback.snd q u)
      (cartesianMarks p u s hs) (cartesianMarks q u t ht))
    (hA : pullback.fst (pullback.fst p u) (pullback.fst p u) ≫ A.iso.hom ≫ pullback.fst q u =
      pullback.snd (pullback.fst p u) (pullback.fst p u) ≫ A.iso.hom ≫ pullback.fst q u) :
    ∃! a : MarkedFamilyIso p q s t, a.cartesian u hs ht = A :=
  markedFamilyIso_descend_of_effectiveEpis u p q s t hs ht A hA

/-- The same marked descent is effective through a quasi-compact faithfully
flat base morphism, including an arbitrary extension of a ground field. -/
theorem markedFamilyIso_descend_fpqc
    (u : T ⟶ S) [Flat u] [Surjective u] [QuasiCompact u]
    (p : X ⟶ S) (q : Y ⟶ S)
    (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    (hs : ∀ i, s i ≫ p = 𝟙 S) (ht : ∀ i, t i ≫ q = 𝟙 S)
    (A : MarkedFamilyIso (pullback.snd p u) (pullback.snd q u)
      (cartesianMarks p u s hs) (cartesianMarks q u t ht))
    (hA : pullback.fst (pullback.fst p u) (pullback.fst p u) ≫ A.iso.hom ≫ pullback.fst q u =
      pullback.snd (pullback.fst p u) (pullback.fst p u) ≫ A.iso.hom ≫ pullback.fst q u) :
    ∃! a : MarkedFamilyIso p q s t, a.cartesian u hs ht = A :=
  markedFamilyIso_descend_of_effectiveEpis u p q s t hs ht A hA

/-- Between fixed original stable marked families, an isomorphism over a
surjective étale map descends uniquely from its actual overlap condition. -/
theorem stableMarkedCurveIso_descend_etale {g : ℕ}
    (u : T ⟶ S) [Etale u] [Surjective u]
    (F G : StableMarkedCurveFamily S g n)
    (A : cartesianStableFamily F u ⟶ cartesianStableFamily G u)
    (hA :
      let p := pullback.fst F.prestable.projection u
      let q := pullback.fst G.prestable.projection u
      pullback.fst p p ≫ A.iso.hom ≫ q = pullback.snd p p ≫ A.iso.hom ≫ q) :
    ∃! a : F ⟶ G, (cartesianStableFamilyFunctor u).map a = A :=
  markedFamilyIso_descend_fppf u F.prestable.projection G.prestable.projection
    F.prestable.marks G.prestable.marks F.prestable.section_eq G.prestable.section_eq A hA

end WP.AlgebraicGeometry.MarkedCurves
