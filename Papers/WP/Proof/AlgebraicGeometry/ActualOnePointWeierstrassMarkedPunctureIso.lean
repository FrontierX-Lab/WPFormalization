import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedLocalIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedLocalPoleShapes

/-! An original marked isomorphism induces the same pullback on both original punctures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] [IsLocalRing R] (A B : R)

private abbrev M := ShortCubicMarkedLocalRing R A B
private abbrev L := ShortCubicMarkedPuncturedRing R A B
private abbrev t := shortCubic_markedLocalParameter R A B
private abbrev l := algebraMap (M R A B) (L R A B)

private def fromPuncture : Spec (CommRingCat.of (L R A B)) ⟶ projectiveCurve R A B :=
  Spec.map (CommRingCat.ofHom (l R A B)) ≫ shortCubic_fromMarkedLocal R A B

private def fromMonicChart : Spec (CommRingCat.of (zChartAlgebra A B)) ⟶ projectiveCurve R A B :=
  Spec.map (CommRingCat.ofHom (zChartEquiv R A B).toRingHom) ≫ intoCurve R A B 2

omit [IsLocalRing R] in
private theorem overlap_intoCurve :
    Spec.map (CommRingCat.ofHom (affineIntoMarkOverlap R A B)) ≫ intoCurve R A B 2 =
      Spec.map (CommRingCat.ofHom (markIntoAffineOverlap R A B)) ≫ intoCurve R A B 1 := by
  rw [intoCurve, intoCurve, affineIntoMarkOverlap, markIntoAffineOverlap,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

private theorem fromPuncture_fromMonicChart :
    Spec.map (CommRingCat.ofHom (shortCubic_affineToMarkedPunctured R A B)) ≫
      fromMonicChart R A B = fromPuncture R A B := by
  let h := CommRingCat.ofHom (shortCubic_overlapToMarkedPunctured R A B)
  let k := CommRingCat.ofHom (markIntoAffineOverlap R A B)
  let a := CommRingCat.ofHom (algebraMap (chartRing R A B 1) (M R A B))
  have hComp : k ≫ h = a ≫ CommRingCat.ofHom (l R A B) :=
    CommRingCat.hom_ext (RingHom.ext (shortCubic_overlapToMarkedPunctured_mark R A B))
  let w := (zChartEquiv R A B).toCommRingCatIso
  have hStep : Spec.map (CommRingCat.ofHom (shortCubic_affineToMarkedPunctured R A B)) ≫
      fromMonicChart R A B =
      Spec.map h ≫ Spec.map (CommRingCat.ofHom (affineIntoMarkOverlap R A B)) ≫
        intoCurve R A B 2 := by
    change Spec.map (w.inv ≫ CommRingCat.ofHom (affineIntoMarkOverlap R A B) ≫ h) ≫
      Spec.map w.hom ≫ intoCurve R A B 2 = _
    simp only [Spec.map_comp, Category.assoc]
    have hCancel : Spec.map w.inv ≫ Spec.map w.hom ≫ intoCurve R A B 2 =
        intoCurve R A B 2 := by
      rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
    rw [hCancel]
  rw [hStep, overlap_intoCurve]
  change Spec.map h ≫ Spec.map k ≫ intoCurve R A B 1 =
    Spec.map (CommRingCat.ofHom (l R A B)) ≫ Spec.map a ≫ intoCurve R A B 1
  rw [← Spec.map_comp_assoc, hComp, Spec.map_comp_assoc]

variable {R A B} {A' B' : R} (e : MarkedCubicIso R A B A' B')

private abbrev r := markedCubicIso_affineAlgEquiv R A B A' B' e
private abbrev k := markedCubicIso_localPoleRing e

omit [IsLocalRing R] in
private theorem fromMonicChart_iso :
    Spec.map (CommRingCat.ofHom (r e).toRingHom) ≫ fromMonicChart R A' B' =
      fromMonicChart R A B ≫ e.iso.hom := by
  let v := (zChartEquiv R A' B').toCommRingCatIso
  let w := (zChartEquiv R A B).toCommRingCatIso
  let f := (markedCubicIso_affine R A B A' B' e).hom
  change Spec.map (v.inv ≫ Spec.preimage f ≫ w.hom) ≫ Spec.map v.hom ≫ intoCurve R A' B' 2 =
    (Spec.map w.hom ≫ intoCurve R A B 2) ≫ e.iso.hom
  simp only [Spec.map_comp, Category.assoc, Spec.map_preimage, f]
  have hCancel : Spec.map v.inv ≫ Spec.map v.hom ≫ intoCurve R A' B' 2 =
      intoCurve R A' B' 2 := by
    rw [← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  rw [hCancel, markedCubicIso_affine_comp]

private theorem markedLocalParameter_dvd :
    k e (t R A' B') ∣ t R A B := by
  let v := (k e).symm (t R A B)
  have h : shortCubic_markedLocalEvaluation R A' B' v = 0 := by
    have hImage : k e v = t R A B := (k e).apply_symm_apply _
    rw [← markedCubicIso_localPoleRing_evaluation e, hImage,
      shortCubic_markedLocalParameter_evaluation]
  have hv : v ∈ RingHom.ker (shortCubic_markedLocalEvaluation R A' B') := h
  rw [shortCubic_markedLocalEvaluation_kernel, Ideal.mem_span_singleton] at hv
  simpa only [v, RingEquiv.apply_symm_apply] using map_dvd (k e) hv

private theorem markedLocalParameter_unit :
    IsUnit (l R A B (k e (t R A' B'))) :=
  isUnit_of_dvd_unit (map_dvd (l R A B) (markedLocalParameter_dvd e))
    (IsLocalization.Away.algebraMap_isUnit _)

/-- Pullback between the original punctured local rings at the actual marked points. -/
def markedCubicIso_puncturedPoleMap : L R A' B' →+* L R A B :=
  IsLocalization.Away.lift (g := (l R A B).comp (k e).toRingHom) (t R A' B')
    (markedLocalParameter_unit e)

private abbrev χ := markedCubicIso_puncturedPoleMap e

theorem markedCubicIso_puncturedPoleMap_local (m : M R A' B') :
    χ e (l R A' B' m) = l R A B (k e m) :=
  IsLocalization.Away.lift_eq _ _ _

private theorem puncturedPoleMap_intoCurve :
    Spec.map (CommRingCat.ofHom (χ e)) ≫ fromPuncture R A' B' =
      fromPuncture R A B ≫ e.iso.hom := by
  let f := CommRingCat.ofHom (k e).toRingHom
  have he : CommRingCat.ofHom (l R A' B') ≫ CommRingCat.ofHom (χ e) =
      f ≫ CommRingCat.ofHom (l R A B) :=
    CommRingCat.hom_ext (RingHom.ext (markedCubicIso_puncturedPoleMap_local e))
  rw [fromPuncture, ← Spec.map_comp_assoc, he, Spec.map_comp_assoc,
    markedCubicIso_localPoleRing_intoCurve, fromPuncture, Category.assoc]

set_option maxHeartbeats 800000 in
-- The affine and localized rings use the same original Proj overlap through several ring isomorphisms.
/-- The two genuine restriction maps on the original puncture give the same affine pullback. -/
theorem markedCubicIso_puncturedPoleMap_affine (f : zChartAlgebra A' B') :
    χ e (shortCubic_affineToMarkedPunctured R A' B' f) =
      shortCubic_affineToMarkedPunctured R A B (r e f) := by
  let φ := CommRingCat.ofHom (shortCubic_affineToMarkedPunctured R A' B')
  let ψ := CommRingCat.ofHom (shortCubic_affineToMarkedPunctured R A B)
  let q := CommRingCat.ofHom (r e).toRingHom
  let H := CommRingCat.ofHom (χ e)
  have h : Spec.map (φ ≫ H) = Spec.map (q ≫ ψ) := by
    let : Mono (fromMonicChart R A' B') := by
      let : IsOpenImmersion (intoCurve R A' B' 2) := by
        unfold intoCurve
        infer_instance
      change Mono ((Scheme.Spec.mapIso (zChartEquiv R A' B').toCommRingCatIso.op).hom ≫
        intoCurve R A' B' 2)
      infer_instance
    apply (cancel_mono (fromMonicChart R A' B')).mp
    rw [Spec.map_comp_assoc, Spec.map_comp_assoc]
    change Spec.map H ≫ Spec.map φ ≫ fromMonicChart R A' B' =
      Spec.map ψ ≫ Spec.map q ≫ fromMonicChart R A' B'
    calc
      _ = Spec.map H ≫ fromPuncture R A' B' :=
        congrArg (fun arrow => Spec.map H ≫ arrow) (fromPuncture_fromMonicChart R A' B')
      _ = fromPuncture R A B ≫ e.iso.hom := puncturedPoleMap_intoCurve e
      _ = (Spec.map ψ ≫ fromMonicChart R A B) ≫ e.iso.hom :=
        congrArg (fun arrow => arrow ≫ e.iso.hom) (fromPuncture_fromMonicChart R A B).symm
      _ = Spec.map ψ ≫ (fromMonicChart R A B ≫ e.iso.hom) := Category.assoc _ _ _
      _ = _ := congrArg (fun arrow => Spec.map ψ ≫ arrow) (fromMonicChart_iso e).symm
  have hRing : φ ≫ H = q ≫ ψ := Spec.map_injective h
  exact congrArg (fun m : CommRingCat.of (zChartAlgebra A' B') ⟶ CommRingCat.of (L R A B) => m f)
    hRing

/-- Multiplication by the same power of the actual marked parameter still
clears a pole after pullback along the original marked isomorphism. -/
theorem markedCubicIso_affine_preserves_poleBound (n : ℕ) (f : zChartAlgebra A' B')
    (h : ∃ v : M R A' B', l R A' B' v =
      l R A' B' (t R A' B') ^ n * shortCubic_affineToMarkedPunctured R A' B' f) :
    ∃ v : M R A B, l R A B v =
      l R A B (t R A B) ^ n * shortCubic_affineToMarkedPunctured R A B (r e f) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw⟩ := markedLocalParameter_dvd e
  have hV := congrArg (χ e) hv
  rw [map_mul, map_pow, markedCubicIso_puncturedPoleMap_local,
    markedCubicIso_puncturedPoleMap_local, markedCubicIso_puncturedPoleMap_affine] at hV
  refine ⟨k e v * w ^ n, ?_⟩
  rw [map_mul, map_pow, hV, hw, map_mul, mul_pow]
  ring

/-- The actual marked maps preserve the true degree-two and degree-three profiles. -/
theorem markedCubicIso_affine_hasPoleShapes :
    let G := algebraMap R (zChartAlgebra A B)
    ∃ a b c s d : R,
      r e (zChartAlgebraX A' B') = G c + G s * zChartAlgebraX A B ∧
      r e (zChartAlgebraY A' B') = G a + G b * zChartAlgebraX A B + G d * zChartAlgebraY A B := by
  let g := algebraMap (chartRing R A' B' 1) (M R A' B') (shortCubic_markedPoleFactor R A' B')
  obtain ⟨hx, hy⟩ := shortCubic_affineToMarkedPunctured_clears_coordinates R A' B'
  have hX := markedCubicIso_affine_preserves_poleBound e 2 (zChartAlgebraX A' B') ⟨g, hx.symm⟩
  have hY := markedCubicIso_affine_preserves_poleBound e 3 (zChartAlgebraY A' B') ⟨g, hy.symm⟩
  obtain ⟨c, s, d, hcx, hd⟩ := shortCubic_affine_poleProfile R A B 2 (by decide) _ hX
  obtain ⟨a, b, d', hay, _⟩ := shortCubic_affine_poleProfile R A B 3 le_rfl _ hY
  refine ⟨a, b, c, s, d', ?_, hay⟩
  simpa only [hd (by decide), map_zero, zero_mul, add_zero] using hcx

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
