import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalClosedFibreLiftNoetherian
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalPositiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneGeneratedOpenFlatDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreCover

/-! Every point of the original canonical section comparison is in
its actual generated open, including the original contracted components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g m : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j

set_option maxRecDepth 5300 in
set_option maxHeartbeats 8100000 in
-- Generation descends in the actual inherited frames of the original field extension.
private theorem actualForgetOnlyMarkFibre_hasPositiveCover_overField
    {K : Type} [Field K] [CharZero K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    actualZariskiLineSectionProj_hasPositiveCover (fun i => pullback.fst (q F) y ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O (u F O A) (pullback.fst (q F) y)) := by
  let K' := AlgebraicClosure K
  let l := Spec.algebraMap K K'
  let t := l ≫ y
  let e := actualFibreFieldProjection (L := K') (q F) y
  let H := actualFibreFieldProjection_isPullback (L := K') (q F) y
  let f := pullback.fst (q F) y
  let f' := pullback.fst (q F) t
  let W (i : Fin m) := f ⁻¹ᵁ O i
  let V (i : Fin m) := f' ⁻¹ᵁ O i
  let E (i : Fin m) := e ⁻¹ᵁ W i
  have hW : iSup W = ⊤ := f.iSup_preimage_eq_top hO
  have hV : iSup V = ⊤ := f'.iSup_preimage_eq_top hO
  have hE : iSup E = ⊤ := e.iSup_preimage_eq_top hW
  let M := (Scheme.Modules.pullback f).obj (L F)
  let N := (Scheme.Modules.pullback f').obj (L F)
  let B := actualRankOneFrame_pullback O A f (Iso.refl M) hO
  let D := actualRankOneFrame_pullback O A f' (Iso.refl N) hO
  have hf : e ≫ f = f' := by
    change ((iteratedPullbackIso (q F) y l).inv ≫ pullback.fst (pullback.snd (q F) y) l) ≫
      pullback.fst (q F) y = _
    rw [Category.assoc, ← iteratedPullbackIso_fst (q F) y l, Iso.inv_hom_id_assoc]
  let β : (Scheme.Modules.pullback e).obj M ≅ N :=
    (Scheme.Modules.pullbackComp e f).app (L F) ≪≫ (Scheme.Modules.pullbackCongr hf).app (L F)
  let C := actualRankOneFrame_pullback W B e β hW
  let _ : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have hSurj : Function.Surjective e := by
    intro x
    have hb : l (IsLocalRing.closedPoint K') = pullback.snd (q F) y x := Subsingleton.elim _ _
    obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback H x
      (IsLocalRing.closedPoint K') hb.symm
    exact ⟨v, hv⟩
  let _ : IsProper (q F) := F.prestable.proper
  let _ : IsProper (pullback.snd (q F) y) := inferInstance
  let _ : CharZero K' := charZero_of_injective_ringHom (algebraMap K K').injective
  have hCover := actualForgetOnlyMarkFibre_hasPositiveCover F t O A hO hAff hRange
  have huW : (fun i j => (actualOpenFrameTransition W B i j).val) =
      actualZariskiGluedLine_restrictTransition O (u F O A) f :=
    actualRankOneFrame_pullback_transition O A f (Iso.refl M) hO
  have huV := actualRankOneFrame_pullback_transition O A f' (Iso.refl N) hO
  have huE := actualRankOneFrame_pullback_transition W B e β hW
  apply (actualZariskiLineSectionProj_generatedOpen_eq_top_iff _ _).mp
  change actualZariskiLineSectionProj_generatedOpen W
    (actualZariskiGluedLine_restrictTransition O (u F O A) f) = ⊤
  rw [← huW]
  apply actualRankOneGeneratedOpen_eq_top_of_surjectiveFlatBaseChange H W B hW hSurj
  intro x
  obtain ⟨d, hd, s, i, hx⟩ := hCover x
  have hMem : x ∈ actualZariskiLinePowerSections_nonvanishing V
      (actualZariskiGluedLine_restrictTransition O (u F O A) f') s := Opens.mem_iSup.mpr ⟨i, hx⟩
  obtain ⟨s₀, hs₀⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq V huV.symm s
  let s₁ := actualRankOnePowerSections_isoOfSheafIso V D E C (Iso.refl N) hV hE d s₀
  have hs₁ :=
    actualRankOnePowerSections_isoOfSheafIso_nonvanishing V D E C (Iso.refl N) hV hE s₀
  obtain ⟨s₂, hs₂⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq E huE s₁
  have hAt : x ∈ actualZariskiLinePowerSections_nonvanishing E _ s₂ := by
    have hOpen := hs₂.trans (hs₁.trans hs₀)
    exact (congrArg (fun U => x ∈ U) hOpen).mpr hMem
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hAt
  exact ⟨d, hd, s₂, k, hk⟩

set_option maxRecDepth 5500 in
set_option maxHeartbeats 9000000 in
-- Lift the original fibre sections and descend through the exact prime localization.
/-- Over an original Noetherian affine complex base in genus at least two, the
full original curve lies in the canonical power generated open. -/
theorem actualForgetOnlyMarkCanonical_generatedOpen_eq_top [IsNoetherianRing R] [Algebra ℂ R]
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    actualZariskiLineSectionProj_generatedOpen O (u F O A) = ⊤ := by
  apply (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O (u F O A)).mpr
  intro x
  let z := q F x
  let T := Localization.AtPrime z.asIdeal
  let _ : Algebra ℂ T := ((algebraMap R T).comp (algebraMap ℂ R)).toAlgebra
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let v := pullback.fst (q F) b
  let k := IsLocalRing.ResidueField T
  let t := Spec.algebraMap T k
  let r := pullback.fst (q G) t
  let H := actualAffineFibreToPrimeLocalization_isPullback (q F) z
  let e := H.isoPullback
  let j := actualAffineFibreToPrimeLocalization (q F) z
  have he : e.hom ≫ r = j := H.isoPullback_hom_fst
  let _ : IsProper (q F) := F.prestable.proper
  let _ : IsAffineHom v := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b)
  let β := actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F b
  let W (i : Fin m) := v ⁻¹ᵁ O i
  let B := actualRankOneFrame_pullback O A v β hO
  have hW : iSup W = ⊤ := v.iSup_preimage_eq_top hO
  have hAffW (i : Fin m) : IsAffineOpen (W i) := (hAff i).preimage v
  let τ : ℂ →+* k := (IsLocalRing.residue T).comp (algebraMap ℂ T)
  let _ : CharZero k := charZero_of_injective_ringHom τ.injective
  have hFibre := actualForgetOnlyMarkFibre_hasPositiveCover_overField G W B t hW hAffW hRange
  obtain ⟨n, hn⟩ :=
    actualForgetOnlyMarkCanonicalPower_lifts_closedFibre_noetherianLocal_of_genusAtLeastTwo
      G W B hRange hW hAffW
  have hFibreRange : x ∈ Set.range ((q F).fiberι z) :=
    (congrArg (fun s : Set (X F) => x ∈ s) ((q F).range_fiberι z)).mpr (by rfl)
  obtain ⟨a, ha⟩ := hFibreRange
  obtain ⟨d, hd, hnD, s, hs⟩ := exists_actualZariskiLinePowerSections_nonvanishing_ge _ _
    hFibre (e.hom a) n
  obtain ⟨s₀, hs₀⟩ := hn d hnD s
  have hMem : e.hom a ∈ r ⁻¹ᵁ
      actualZariskiLinePowerSections_nonvanishing W (u G W B) s₀ := by
    rw [← actualZariskiLinePowerSections_nonvanishing_pullback W (u G W B) r s₀, hs₀]
    exact hs
  have hLoc : a ∈ j ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing W (u G W B) s₀ := by
    rw [← he, Scheme.Hom.comp_preimage]
    exact hMem
  have hB := actualRankOneFrame_pullback_transition O A v β hO
  obtain ⟨s₁, hs₁⟩ :=
    actualZariskiLinePowerSections_nonvanishing_of_coefficients_eq W hB s₀
  obtain ⟨s₂, hs₂⟩ := actualRankOnePowerSections_primeLocalization_fibreNonvanishing
    (q F) O A hO z s₁
  have hGlob : a ∈ (q F).fiberι z ⁻¹ᵁ
      actualZariskiLinePowerSections_nonvanishing O (u F O A) s₂ := by
    let i := (q F).fiberι z
    let V (k : Fin m) := i ⁻¹ᵁ O k
    let w := actualZariskiGluedLine_restrictTransition O (u F O A) i
    let w' := actualZariskiGluedLine_restrictTransition O (u F O A) v
    change actualZariskiLinePowerSections_nonvanishing V w
      (actualZariskiLinePowerSections_pullback O (u F O A) i d s₂) =
        j ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing W w' s₁ at hs₂
    change actualZariskiLinePowerSections_nonvanishing W w' s₁ =
      actualZariskiLinePowerSections_nonvanishing W (u G W B) s₀ at hs₁
    have hPre := (actualZariskiLinePowerSections_nonvanishing_pullback O (u F O A) i s₂).symm
    rw [hPre, hs₂, hs₁]
    exact hLoc
  have hAt : x ∈ actualZariskiLinePowerSections_nonvanishing O (u F O A) s₂ := by
    have hPoint := ((q F).fiberι z).mem_preimage.mp hGlob
    rwa [ha] at hPoint
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hAt
  exact ⟨d, hd, s₂, i, hi⟩

end WP.AlgebraicGeometry.MarkedCurves
