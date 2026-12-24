import Papers.WP.Proof.Geometry.RelativeProjectiveLineStandardMark
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Rigidity of the standard three ordered sections on the genuine
relative projective line deduced on the actual affine cover of any base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.Prestable
open scoped WP.Geometry.RelativeP1

namespace WP.Geometry.RelativeP1

variable (K : Type) [Field K]

private abbrev p := NonzeroProjectiveLine.lineStructureMorphism K

@[reassoc]
theorem originalRelativeMark_ground {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of K))
    (i : Fin 3) : originalRelativeMark K y i ≫ pullback.snd (p K) y = 𝟙 _ :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem originalRelativeMark_fst {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of K))
    (i : Fin 3) : originalRelativeMark K y i ≫ pullback.fst (p K) y =
      y ≫ ProjectiveLineSpecialPoints.specialPoint K i :=
  pullback.lift_fst _ _ _

/-- The genuinely Cartesian base change preserves the original ordered sections. -/
def originalRelativeMark_baseChange {S T : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of K)) (u : T ⟶ S) :
    MarkedFamilyIso (pullback.snd (pullback.snd (p K) y) u) (pullback.snd (p K) (u ≫ y))
      (cartesianMarks _ u (originalRelativeMark K y) (originalRelativeMark_ground K y))
      (originalRelativeMark K (u ≫ y)) := by
  refine ⟨iteratedPullbackIso (p K) y u, iteratedPullbackIso_snd (p K) y u, ?_⟩
  intro i
  apply pullback.hom_ext
  · simp only [Category.assoc, iteratedPullbackIso_fst, cartesianMarks_fst_assoc,
      originalRelativeMark_fst]
  · simp only [Category.assoc, iteratedPullbackIso_snd, cartesianMarks_snd,
      originalRelativeMark_ground]

/-- The rigidity readout applies to every morphism from an affine base
to the original ground field. -/
theorem originalRelativeMark_affine_automorphism_subsingleton (R : Type) [CommRing R]
    (y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) :
    Subsingleton (MarkedFamilyIso (pullback.snd (p K) y) (pullback.snd (p K) y)
      (originalRelativeMark K y) (originalRelativeMark K y)) := by
  let ρ := (Spec.preimage y).hom.comp (Polynomial.evalRingHom (0 : K))
  have h : basePoint K R ρ = y := by
    rw [basePoint, ← Spec.map_preimage y]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change (Spec.preimage y).hom ((C r).eval 0) = (Spec.preimage y).hom r
    rw [Polynomial.eval_C]
  rw [← h]
  exact originalRelativeMark_automorphism_subsingleton K R ρ

/-- Fixing the three original sections leaves only the identity over
every base scheme, even with nilpotents. -/
theorem originalRelativeMark_whole_automorphism_subsingleton {S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of K)) :
    Subsingleton (MarkedFamilyIso (pullback.snd (p K) y) (pullback.snd (p K) y)
      (originalRelativeMark K y) (originalRelativeMark K y)) := by
  let q := pullback.snd (p K) y
  let s := originalRelativeMark K y
  let hs := originalRelativeMark_ground K y
  have h (a : MarkedFamilyIso q q s s) : a.iso = Iso.refl _ := by
    apply Iso.ext
    let U : (pullback (p K) y).OpenCover := S.affineOpenCover.openCover.pullback₁ q
    apply U.hom_ext
    intro i
    let u := S.affineOpenCover.f i
    change pullback.fst q u ≫ a.iso.hom = pullback.fst q u ≫ 𝟙 _
    let A := originalRelativeMark_baseChange K y u
    let b := a.cartesian u hs hs
    have hB : A.symm.trans (b.trans A) = MarkedFamilyIso.refl _ _ :=
      (originalRelativeMark_affine_automorphism_subsingleton K _ (u ≫ y)).allEq _ _
    have hb := congrArg (fun f => A.iso.hom ≫ f.iso.hom ≫ A.iso.inv) hB
    have hh : b.iso.hom = 𝟙 _ := by
      simpa only [MarkedFamilyIso.trans, MarkedFamilyIso.symm, MarkedFamilyIso.refl,
        Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.id_comp, Iso.refl_hom,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using hb
    rw [← a.cartesian_hom_fst u hs hs, hh, Category.id_comp, Category.comp_id]
  exact ⟨fun a b => MarkedFamilyIso.ext_iso ((h a).trans (h b).symm)⟩

/-- An original relative marked family can have at most one marked
trivialization to the standard actual projective line. -/
theorem originalRelativeMark_trivialization_subsingleton {X S : Scheme.{0}}
    (y : S ⟶ Spec (CommRingCat.of K)) (q : X ⟶ S) (s : Fin 3 → (S ⟶ X)) :
    Subsingleton (MarkedFamilyIso q (pullback.snd (p K) y) s (originalRelativeMark K y)) := by
  refine ⟨fun a b => ?_⟩
  have h := (originalRelativeMark_whole_automorphism_subsingleton K y).allEq
    (a.symm.trans a) (a.symm.trans b)
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_epi a.iso.inv).mp
  exact congrArg (fun f => f.iso.hom) h

end WP.Geometry.RelativeP1
