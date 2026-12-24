import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineChartIsomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveBaseChangeAffine

/-! The affine pullback of an actual marked isomorphism commutes with scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {A B A' B' : R}

private abbrev u := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev q := toBase R A B
private abbrev q' := toBase R A' B'

private def pulledCubicIso (e : MarkedCubicIso R A B A' B') :
    pullback (q (A := A) (B := B)) (u (R := R) (S := S)) ≅
      pullback (q' (A' := A') (B' := B')) (u (R := R) (S := S)) := by
  let f := actualBaseChangedRelativeMap e.iso.hom (q' (A' := A') (B' := B')) (u (R := R) (S := S))
  let : IsIso f :=
    (isPullback_actualBaseChangedRelativeMap _ _ _).isIso_fst_of_isIso (by infer_instance)
  exact pullback.congrHom e.hom_over.symm rfl ≪≫ asIso f

private theorem pulledCubicIso_fst (e : MarkedCubicIso R A B A' B') :
    (pulledCubicIso (S := S) e).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ e.iso.hom := by
  rw [pulledCubicIso, Iso.trans_hom, Category.assoc, asIso_hom, actualBaseChangedRelativeMap_fst,
    ← Category.assoc]
  simp [pullback.congrHom]

private theorem pulledCubicIso_snd (e : MarkedCubicIso R A B A' B') :
    (pulledCubicIso (S := S) e).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [pulledCubicIso, Iso.trans_hom, Category.assoc, asIso_hom, actualBaseChangedRelativeMap_snd]
  simp [pullback.congrHom]

set_option maxHeartbeats 1200000 in
-- Both structural triangles are transported along the literal pullback.
/-- An actual marked cubic isomorphism induces the same marked isomorphism
between the actual scalar-changed cubics. -/
def markedCubicIsoScalarChange (e : MarkedCubicIso R A B A' B') :
    MarkedCubicIso S (algebraMap R S A) (algebraMap R S B)
      (algebraMap R S A') (algebraMap R S B') := by
  let E := projectiveCurveBaseChange R S A B
  let E' := projectiveCurveBaseChange R S A' B'
  let F := pulledCubicIso (S := S) e
  refine ⟨E ≪≫ F ≪≫ E'.symm, ?_, ?_⟩
  · have h : E'.inv ≫ toBase S (algebraMap R S A') (algebraMap R S B') = pullback.snd _ _ := by
      rw [← projectiveCurveBaseChange_toBase R S A' B', Iso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h, F, pulledCubicIso_snd, E,
      projectiveCurveBaseChange_toBase]
  · intro i
    change mark S (algebraMap R S A) (algebraMap R S B) ≫
      (E ≪≫ F ≪≫ E'.symm).hom = mark S (algebraMap R S A') (algebraMap R S B')
    apply (cancel_mono E'.hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    dsimp only [E, E']
    rw [← Category.assoc, projectiveCurveBaseChange_mark, projectiveCurveBaseChange_mark]
    apply pullback.hom_ext
    · have hMark : mark R A B ≫ e.iso.hom = mark R A' B' := e.marks i
      simp only [Category.assoc, F, pulledCubicIso_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, hMark]
    · simp only [Category.assoc, F, pulledCubicIso_snd, pullback.lift_snd]

theorem markedCubicIsoScalarChange_comp (e : MarkedCubicIso R A B A' B') :
    (markedCubicIsoScalarChange (S := S) e).iso.hom ≫ projectiveCurveScalarMorphism R S A' B' =
      projectiveCurveScalarMorphism R S A B ≫ e.iso.hom := by
  simp only [markedCubicIsoScalarChange, projectiveCurveScalarMorphism, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, pulledCubicIso_fst]

private def monicInto {T : Type} [CommRing T] (a b : T) :
    Spec (CommRingCat.of (zChartAlgebra a b)) ⟶ projectiveCurve T a b :=
  Spec.map (CommRingCat.ofHom (zChartEquiv T a b).toRingHom) ≫ intoCurve T a b 2

private instance monicInto_mono {T : Type} [CommRing T] (a b : T) : Mono (monicInto a b) := by
  let : IsOpenImmersion (intoCurve T a b 2) := by unfold intoCurve; infer_instance
  change Mono ((Scheme.Spec.mapIso (zChartEquiv T a b).toCommRingCatIso.op).hom ≫
    intoCurve T a b 2)
  infer_instance

private theorem monicAffine_comp {T : Type} [CommRing T] {a b a' b' : T}
    (e : MarkedCubicIso T a b a' b') :
    Spec.map (CommRingCat.ofHom (markedCubicIso_affineAlgEquiv T a b a' b' e).toRingHom) ≫
        monicInto a' b' =
      monicInto a b ≫ e.iso.hom := by
  let l := Spec.map (CommRingCat.ofHom (zChartEquiv T a b).toRingHom)
  let l' := Spec.map (CommRingCat.ofHom (zChartEquiv T a' b').toRingHom)
  let F := (markedCubicIso_affine T a b a' b' e).hom
  let g := Spec.map (CommRingCat.ofHom (markedCubicIso_affineAlgEquiv T a b a' b' e).toRingHom)
  have h : g ≫ l' = l ≫ F := by
    calc
      g ≫ l' = l ≫ Spec.map (Spec.preimage F) := by
        dsimp only [g, l, l']
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        change zChartEquiv T a b
          ((Spec.preimage F).hom ((zChartEquiv T a' b').symm (zChartEquiv T a' b' z))) =
            zChartEquiv T a b ((Spec.preimage F).hom z)
        rw [RingEquiv.symm_apply_apply]
      _ = _ := by rw [Spec.map_preimage]
  change g ≫ l' ≫ intoCurve T a' b' 2 = (l ≫ intoCurve T a b 2) ≫ e.iso.hom
  dsimp only [F] at h
  rw [← Category.assoc, h, Category.assoc, markedCubicIso_affine_comp, Category.assoc]

private theorem monicScalar_comp (a b : R) :
    Spec.map (CommRingCat.ofHom (zChartAlgebraScalarMap (algebraMap R S) a b)) ≫ monicInto a b =
      monicInto (algebraMap R S a) (algebraMap R S b) ≫
        projectiveCurveScalarMorphism R S a b := by
  let E := zChartEquiv S (algebraMap R S a) (algebraMap R S b)
  let l := zChartAlgebraScalarMap (algebraMap R S) a b
  let e := zChartEquiv R a b
  have h := projectiveCurveScalarMorphism_affine R S a b
  have hRing : E.toRingHom.comp ((E.symm.toRingHom.comp l).comp e.toRingHom) =
      l.comp e.toRingHom := by
    ext z
    simp [RingHom.comp_apply, RingEquiv.apply_symm_apply]
  have hMap := congrArg (fun g => Spec.map (CommRingCat.ofHom E.toRingHom) ≫ g) h
  simp only [← Category.assoc, ← Spec.map_comp] at hMap
  change Spec.map (CommRingCat.ofHom
      (E.toRingHom.comp ((E.symm.toRingHom.comp l).comp e.toRingHom))) ≫ intoCurve R a b 2 =
    monicInto (algebraMap R S a) (algebraMap R S b) ≫
      projectiveCurveScalarMorphism R S a b at hMap
  rw [hRing] at hMap
  change Spec.map (CommRingCat.ofHom l) ≫
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ intoCurve R a b 2 = _
  rw [← Category.assoc, ← Spec.map_comp]
  exact hMap

set_option maxHeartbeats 1200000 in
-- The triangles involve the two dependent scalar-changed chart rings.
/-- The actual affine algebra comparison for a marked isomorphism is a commutative
square with the two literal coefficient-change maps. -/
theorem markedCubicIso_affineAlgEquiv_scalarChange (e : MarkedCubicIso R A B A' B') :
    (zChartAlgebraScalarMap (algebraMap R S) A B).comp
        (markedCubicIso_affineAlgEquiv R A B A' B' e).toRingHom =
      (markedCubicIso_affineAlgEquiv S _ _ _ _
        (markedCubicIsoScalarChange (S := S) e)).toRingHom.comp
        (zChartAlgebraScalarMap (algebraMap R S) A' B') := by
  let eS := markedCubicIsoScalarChange (S := S) e
  let g := Spec.map (CommRingCat.ofHom (markedCubicIso_affineAlgEquiv R A B A' B' e).toRingHom)
  let gS := Spec.map (CommRingCat.ofHom (markedCubicIso_affineAlgEquiv S _ _ _ _ eS).toRingHom)
  let l := Spec.map (CommRingCat.ofHom (zChartAlgebraScalarMap (algebraMap R S) A B))
  let l' := Spec.map (CommRingCat.ofHom (zChartAlgebraScalarMap (algebraMap R S) A' B'))
  have h : l ≫ g = gS ≫ l' := by
    apply (cancel_mono (monicInto A' B')).mp
    have hAffine : g ≫ monicInto A' B' = monicInto A B ≫ e.iso.hom := monicAffine_comp e
    have hAffineS : gS ≫ monicInto (algebraMap R S A') (algebraMap R S B') =
        monicInto (algebraMap R S A) (algebraMap R S B) ≫ eS.iso.hom := monicAffine_comp eS
    have hScalar : l ≫ monicInto A B = monicInto (algebraMap R S A) (algebraMap R S B) ≫
        projectiveCurveScalarMorphism R S A B := monicScalar_comp A B
    have hScalar' : l' ≫ monicInto A' B' = monicInto (algebraMap R S A') (algebraMap R S B') ≫
        projectiveCurveScalarMorphism R S A' B' := monicScalar_comp A' B'
    have hIso : eS.iso.hom ≫ projectiveCurveScalarMorphism R S A' B' =
        projectiveCurveScalarMorphism R S A B ≫ e.iso.hom := markedCubicIsoScalarChange_comp e
    calc
      (l ≫ g) ≫ monicInto A' B' = l ≫ g ≫ monicInto A' B' := Category.assoc _ _ _
      _ = l ≫ monicInto A B ≫ e.iso.hom := congrArg (fun k => l ≫ k) hAffine
      _ = (l ≫ monicInto A B) ≫ e.iso.hom := (Category.assoc _ _ _).symm
      _ = (monicInto (algebraMap R S A) (algebraMap R S B) ≫
          projectiveCurveScalarMorphism R S A B) ≫ e.iso.hom :=
        congrArg (fun k => k ≫ e.iso.hom) hScalar
      _ = monicInto (algebraMap R S A) (algebraMap R S B) ≫
          projectiveCurveScalarMorphism R S A B ≫ e.iso.hom := Category.assoc _ _ _
      _ = monicInto (algebraMap R S A) (algebraMap R S B) ≫
          eS.iso.hom ≫ projectiveCurveScalarMorphism R S A' B' :=
        congrArg (fun k => monicInto (algebraMap R S A) (algebraMap R S B) ≫ k) hIso.symm
      _ = (monicInto (algebraMap R S A) (algebraMap R S B) ≫ eS.iso.hom) ≫
          projectiveCurveScalarMorphism R S A' B' := (Category.assoc _ _ _).symm
      _ = (gS ≫ monicInto (algebraMap R S A') (algebraMap R S B')) ≫
          projectiveCurveScalarMorphism R S A' B' :=
        congrArg (fun k => k ≫ projectiveCurveScalarMorphism R S A' B') hAffineS.symm
      _ = gS ≫ monicInto (algebraMap R S A') (algebraMap R S B') ≫
          projectiveCurveScalarMorphism R S A' B' := Category.assoc _ _ _
      _ = gS ≫ l' ≫ monicInto A' B' := congrArg (fun k => gS ≫ k) hScalar'.symm
      _ = (gS ≫ l') ≫ monicInto A' B' := (Category.assoc _ _ _).symm
  have h' := congrArg Spec.preimage h
  simp only [Spec.preimage_comp, Spec.preimage_map, g, gS, l, l'] at h'
  exact congrArg CommRingCat.Hom.hom h'

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
