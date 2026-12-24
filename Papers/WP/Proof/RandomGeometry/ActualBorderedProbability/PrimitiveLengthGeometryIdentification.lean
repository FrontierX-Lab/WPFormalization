import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthMeasure
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricWaistTransport

/-! A genuine intertwining isometry identifies the literal primitive
conjugacy classes and physical lengths with those of the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel PrimitiveAxisBridge

universe u v

private theorem conjugateOrInverse_mulEquiv {A B : Subgroup DeckIsometry}
    (e : A ≃* B) (a b : A) : conjugateOrInverse (e a) (e b) ↔ conjugateOrInverse a b := by
  constructor
  · rintro ⟨d, h | h⟩
    · exact ⟨e.symm d, Or.inl (by
        simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg e.symm h)⟩
    · exact ⟨e.symm d, Or.inr (by
        simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg e.symm h)⟩
  · rintro ⟨d, h | h⟩
    · exact ⟨e d, Or.inl (by simpa only [map_mul, map_inv] using congrArg e h)⟩
    · exact ⟨e d, Or.inr (by simpa only [map_mul, map_inv] using congrArg e h)⟩

private def transportPrimitiveAxis {A B : Subgroup DeckIsometry} {U V : Set ℍ}
    (hV : V = univ) (e : A ≃* B) (E : DeckIsometry)
    (hAct : ∀ a : A, ∀ z : ℍ, E (a.val z) = (e a).val (E z)) (a : PrimitiveAxis A U) :
    PrimitiveAxis B V where
  deck := e a.deck
  axis := E ∘ a.axis
  isometry := E.isometry.comp a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    change (e a.deck).val (E (a.axis t)) = E (a.axis (t + a.period))
    rw [← hAct, a.translates]
  in_domain t := by rw [hV]; exact mem_univ _
  primitive b k hk he := by
    apply a.primitive (e.symm b) k hk
    simpa only [map_pow, MulEquiv.symm_apply_apply] using congrArg e.symm he

/-- The native primitive length measure agrees on all Borel sets with
the physical periods of the original complete quotient presentation. -/
theorem actualPrimitiveDeckLengthMeasure_eq_geometry (Γ : SurfaceGroup)
    (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u, v} S) (hS : S.domain = univ)
    (h : DeckRegularity S) (E : DeckIsometry) (hE : IsometricDeckConjugacy Γ (sourceGroup S h) E) :
    actualPrimitiveDeckLengthMeasure Γ =
      Measure.sum (fun c : C.Primitive => Measure.dirac (C.length c)) := by
  let l := surfaceLift Γ
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let d := axisDeckEquiv Γ l
  let q := isometricDeckEquiv Γ (sourceGroup S h) E hE
  let e := d.trans (q.trans (sourceDeckEquiv S))
  have hAction (a : DeckGroup l.group) (z : ℍ) : E (a.val z) = (e a).val (E z) := by
    calc
      E (a.val z) = E ((d a : PSL2) • z) := by
        change E (a.val z) = E ((l.equivalence ((deckEquiv l.group).symm a) : PSL2) • z)
        rw [lift_action, ← deckEquiv_apply, MulEquiv.apply_symm_apply]
      _ = (q (d a) : PSL2) • E z := isometricDeckEquiv_action Γ (sourceGroup S h) E hE (d a) z
      _ = (e a).val (E z) := (sourceDeckEquiv_action S (q (d a)) (E z)).symm
  have hInvAction (b : S.Γ) (z : ℍ) : E.symm (b.val z) = (e.symm b).val (E.symm z) := by
    apply E.injective
    rw [E.apply_symm_apply, hAction, MulEquiv.apply_symm_apply, E.apply_symm_apply]
  let F := transportPrimitiveAxis hS e E hAction (U := univ)
  let T := transportPrimitiveAxis rfl e.symm E.symm hInvAction (U := S.domain)
  let A := Classes.Primitive l.group
  let f (c : A) := C.classOf (F (Classes.representative l.group c))
  let t (c : C.Primitive) := Classes.classOf l.group (T (C.representative c))
  have hLeft (c : A) : t (f c) = c := by
    conv_rhs => rw [← Classes.class_representative l.group c]
    apply (Classes.class_eq_iff l.group _ _).mpr
    apply (conjugateOrInverse_mulEquiv e _ _).mp
    have hRel := (C.class_eq_iff (C.representative (f c)) (F (Classes.representative l.group c))).mp
      (C.class_representative (f c))
    simpa only [f, F, T, t, transportPrimitiveAxis, MulEquiv.apply_symm_apply] using hRel
  have hRight (c : C.Primitive) : f (t c) = c := by
    conv_rhs => rw [← C.class_representative c]
    apply (C.class_eq_iff _ _).mpr
    apply (conjugateOrInverse_mulEquiv e.symm _ _).mp
    have hRel := (Classes.class_eq_iff l.group (Classes.representative l.group (t c))
      (T (C.representative c))).mp (Classes.class_representative l.group (t c))
    simpa only [f, F, T, t, transportPrimitiveAxis, MulEquiv.symm_apply_apply] using hRel
  let bridge : A ≃ C.Primitive := ⟨f, t, hLeft, hRight⟩
  have hLen (c : A) : C.length (bridge c) = Classes.length l.group c :=
    C.period_class (F (Classes.representative l.group c))
  let : MeasurableSpace A := ⊤
  have hMeas : Measurable (Classes.length l.group) := fun _ _ => trivial
  change (Measure.count.map (Classes.length l.group)) = _
  rw [Measure.count, Measure.map_sum hMeas.aemeasurable]
  simp_rw [Measure.map_dirac' hMeas]
  let mass (c : C.Primitive) := Measure.dirac (C.length c)
  calc
    _ = Measure.sum (mass ∘ bridge) := by
      apply congrArg Measure.sum
      funext c
      change Measure.dirac (Classes.length l.group c) = Measure.dirac (C.length (bridge c))
      rw [hLen]
    _ = _ := Measure.sum_comp_equiv bridge mass

end WP.V5.Local.BorderedWP
