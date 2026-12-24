import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalMarkedSectionPullback

/-! The actual original contraction coequalizes its scheme-theoretic kernel pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A topological quotient identifying the structure sheaf has its actual
scheme kernel pair as an effective epimorphism. -/
theorem actualContraction_effectiveEpi_of_quotient_sections {E X : Scheme.{0}}
    (c : E ⟶ X) (hQuot : IsQuotientMap c) (hApp : ∀ U : X.Opens, IsIso (c.app U)) :
    EffectiveEpi c := by
  let _ : Epi c := actualContraction_epi_of_surjective_sections c hQuot.surjective hApp
  have hDesc {W : Scheme.{0}} (m : E ⟶ W)
      (hm : ∀ {Z : Scheme.{0}} (a b : Z ⟶ E), a ≫ c = b ≫ c → a ≫ m = b ≫ m) :
      ∃ v : X ⟶ W, c ≫ v = m := by
    apply actualContraction_exists_morphism_desc c hQuot hApp m
    intro x y hxy
    obtain ⟨z,hx,hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := c) x y hxy
    have hEq := hm (pullback.fst c c) (pullback.snd c c) pullback.condition
    simpa only [Scheme.Hom.comp_apply,hx,hy] using
      congrArg (fun k : pullback c c ⟶ W => k z) hEq
  exact ⟨⟨{
    desc := fun {_} m hm => (hDesc m hm).choose
    fac := fun {_} m hm => (hDesc m hm).choose_spec
    uniq := fun {_} m hm v hv => (cancel_epi c).mp (hv.trans (hDesc m hm).choose_spec.symm)
  }⟩⟩

/-- The original one-point stable contraction is an effective epimorphism
on the actual family obtained over any base scheme of choices. -/
theorem actualPullbackUniversalSectionContraction_effectiveEpi
    {S T : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
    {g : ℕ} (F : StableMarkedCurveFamily S g 0) (s : T ⟶ F.prestable.curve) :
    EffectiveEpi (actualPullbackUniversalSectionContraction F s) :=
  actualContraction_effectiveEpi_of_quotient_sections
    (actualPullbackUniversalSectionContraction F s)
    (actualPullbackUniversalSectionContraction_isQuotientMap F s)
    (actualPullbackUniversalSectionContraction_app_isIso F s)

/-- A second arbitrary base change gives a Cartesian square of the same
actual chosen contractions, using the literal iterated pullback projections. -/
theorem actualPullbackUniversalSectionContraction_iterated_isPullback
    {S T U : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
    {g : ℕ} (F : StableMarkedCurveFamily S g 0) (s : T ⟶ F.prestable.curve) (u : U ⟶ T) :
    let p := F.prestable.projection
    let q := pullback.snd p p
    let q' := stableUnpointedUniversalDiagonalProj_toNewPoint F
    let j := (iteratedPullbackIso q' s u).inv ≫ pullback.fst (pullback.snd q' s) u
    let k := (iteratedPullbackIso q s u).inv ≫ pullback.fst (pullback.snd q s) u
    IsPullback j (actualPullbackUniversalSectionContraction F (u ≫ s))
      (actualPullbackUniversalSectionContraction F s) k := by
  intro p q q' j k
  have hJ : j ≫ pullback.fst q' s = pullback.fst q' (u ≫ s) := by
    rw [show j = (iteratedPullbackIso q' s u).inv ≫ pullback.fst (pullback.snd q' s) u from rfl,
      Category.assoc, ← iteratedPullbackIso_fst, Iso.inv_hom_id_assoc]
  have hK : k ≫ pullback.fst q s = pullback.fst q (u ≫ s) := by
    rw [show k = (iteratedPullbackIso q s u).inv ≫ pullback.fst (pullback.snd q s) u from rfl,
      Category.assoc, ← iteratedPullbackIso_fst, Iso.inv_hom_id_assoc]
  have h : IsPullback (j ≫ pullback.fst q' s)
      (actualPullbackUniversalSectionContraction F (u ≫ s))
      (stableUnpointedUniversalDiagonalProj_toProduct F) (k ≫ pullback.fst q s) := by
    rw [hJ,hK]
    exact actualPullbackUniversalSectionContraction_isPullback F (u ≫ s)
  have hSnd {Q : Scheme.{0}} (a : Q ⟶ F.prestable.curve) :
      ((iteratedPullbackIso a s u).inv ≫ pullback.fst (pullback.snd a s) u) ≫ pullback.snd a s =
        pullback.snd a (u ≫ s) ≫ u := by
    rw [Category.assoc, pullback.condition, ← iteratedPullbackIso_snd,
      ← Category.assoc, Iso.inv_hom_id_assoc]
  have hComm : j ≫ actualPullbackUniversalSectionContraction F s =
      actualPullbackUniversalSectionContraction F (u ≫ s) ≫ k := by
    apply pullback.hom_ext
    · change (j ≫ actualPullbackUniversalSectionContraction F s) ≫ pullback.fst q s =
          (actualPullbackUniversalSectionContraction F (u ≫ s) ≫ k) ≫ pullback.fst q s
      rw [Category.assoc, actualPullbackUniversalSectionContraction_fst F s,
        ← Category.assoc, hJ, Category.assoc, hK,
        actualPullbackUniversalSectionContraction_fst F (u ≫ s)]
    · have hs₁ : actualPullbackUniversalSectionContraction F s ≫ pullback.snd q s =
          pullback.snd q' s := actualPullbackUniversalSectionContraction_snd F s
      have hs₂ : actualPullbackUniversalSectionContraction F (u ≫ s) ≫
          pullback.snd q (u ≫ s) = pullback.snd q' (u ≫ s) :=
        actualPullbackUniversalSectionContraction_snd F (u ≫ s)
      rw [Category.assoc, hs₁, show j ≫ pullback.snd q' s = _ from hSnd q',
        Category.assoc, show k ≫ pullback.snd q s = _ from hSnd q,
        ← Category.assoc, hs₂]
  exact h.of_right hComm (actualPullbackUniversalSectionContraction_isPullback F s)

end WP.AlgebraicGeometry.MarkedCurves
