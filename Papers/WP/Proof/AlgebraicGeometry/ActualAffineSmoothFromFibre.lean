import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! At an actual affine point, smoothness of its residue-field fibre
gives smoothness of the original flat locally presented morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Convert the genuinely smooth residue-field fibre to the formally
smooth original stalk, keeping the chosen point on the original morphism. -/
theorem affine_stalk_formallySmooth_of_smooth_fibre (R A : Type)
    [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [Algebra.FinitePresentation R A] (x : Spec (CommRingCat.of A))
    (h : Smooth ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField
      (PrimeSpectrum.comap (algebraMap R A) x))) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R A))).stalkMap x).hom.FormallySmooth := by
  let p := PrimeSpectrum.comap (algebraMap R A) x
  have hSmooth := (MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
    (Spec.fiberToSpecResidueFieldIso R A p)).mp h
  have hRing := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hSmooth
  have hFormal : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber A) :=
    RingHom.formallySmooth_algebraMap.mp hRing.formallySmooth
  let : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber A) := hFormal
  let : x.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hAt := Algebra.IsSmoothAt.of_formallySmooth_fiber p.asIdeal x.asIdeal
  apply (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R A)) x)).mpr
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal x.asIdeal
  change (algebraMap (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime x.asIdeal)).FormallySmooth
  exact RingHom.formallySmooth_algebraMap.mpr
    (Algebra.FormallySmooth.iff_restrictScalars.mp hAt)

/-- Smoothness of the actual residue field fibre detects a smooth open
neighbourhood of the original point on a flat, finitely presented map. -/
theorem stalk_formallySmooth_of_smooth_residue_fibre {X Y : Scheme.{0}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f] (x : X)
    (h : Smooth (f.fiberToSpecResidueField (f x))) :
    (f.stalkMap x).hom.FormallySmooth := by
  wlog hY : ∃ R, Y = Spec R
  · obtain ⟨i, y, hy⟩ := Y.affineCover.exists_eq (f x)
    obtain ⟨z, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hy.symm
    let j := Y.affineCover.f i
    let g := pullback.snd f j
    have he : f (pullback.fst f j z) = j (g z) := congrArg
      (fun a : pullback f j ⟶ Y => a z) pullback.condition
    have h' : Smooth (g.fiberToSpecResidueField (g z)) := by
      rw [he] at h
      exact MorphismProperty.of_isPullback
        (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f j) (g z)) h
    refine (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
      (Scheme.stalkMapIsoOfIsPullback (IsPullback.of_hasPullback f j) z)).mpr ?_
    exact this (f := g) (x := z) (h := h') ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ A, X = Spec A
  · obtain ⟨i, z, rfl⟩ := X.affineCover.exists_eq x
    let j := X.affineCover.f i
    have h' : Smooth ((j ≫ f).fiberToSpecResidueField ((j ≫ f) z)) := by
      let t := (Spec R).fromSpecResidueField (f (j z))
      let _ : Smooth (pullback.snd f t) := h
      let _ : IsOpenImmersion (pullback.snd j (pullback.fst f t)) :=
        MorphismProperty.pullback_snd j (pullback.fst f t) inferInstance
      let _ : Smooth (pullback.snd j (pullback.fst f t) ≫ pullback.snd f t) := inferInstance
      change Smooth (pullback.snd (j ≫ f) t)
      rw [← pullbackRightPullbackFstIso_inv_snd_snd]
      infer_instance
    have hZ := this (f := j ≫ f) (x := z) (R := R) (h := h') ⟨_, rfl⟩
    rwa [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp,
      RingHom.FormallySmooth.respectsIso.cancel_right_isIso] at hZ
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨r, rfl⟩ := Spec.map_surjective f
  let _ : Algebra R A := r.hom.toAlgebra
  let _ : Module.Flat R A := (HasRingHomProperty.Spec_iff (P := @Flat)).mp inferInstance
  let _ : Algebra.FinitePresentation R A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp inferInstance
  exact affine_stalk_formallySmooth_of_smooth_fibre R A x h

/-- A smooth point of an actual residue-field fibre detects a smooth
point of its original flat, locally finitely presented morphism. -/
theorem mem_smoothLocus_of_mem_residue_fibre_smoothLocus {X Y : Scheme.{0}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f] (x : X)
    (h : ((f.fiberToSpecResidueField (f x)).stalkMap (f.asFiber x)).hom.FormallySmooth) :
    x ∈ f.smoothLocus := by
  let q := f.fiberToSpecResidueField (f x)
  let _ : LocallyOfFinitePresentation q :=
    MorphismProperty.pullback_snd f (Y.fromSpecResidueField (f x)) inferInstance
  let ι := f.fiberι (f x)
  let V := q.smoothLocus
  change f.asFiber x ∈ V at h
  have hV : Smooth (V.ι ≫ q) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    ext v
    exact ⟨fun _ => trivial, fun _ => v.property⟩
  obtain ⟨U, hU, hPre⟩ := ι.isEmbedding.isInducing.isOpen_iff.mp V.2
  let W : X.Opens := ⟨U, hU⟩
  have hW : ι ⁻¹ᵁ W = V := by
    ext v
    exact Set.ext_iff.mp hPre v
  have hx : x ∈ W := by
    rw [← f.fiberι_asFiber x]
    change f.asFiber x ∈ ι ⁻¹ᵁ W
    rwa [hW]
  let j := W.ι
  let w : W := ⟨x, hx⟩
  let t := Y.fromSpecResidueField (f x)
  let H := isPullback_morphismRestrict ι W
  let e := H.isoPullback
  let _ : Smooth ((ι ⁻¹ᵁ W).ι ≫ q) := by
    rw [hW]
    exact hV
  have hProj : e.hom ≫ pullback.snd j ι = (ι ⁻¹ᵁ W).ι := H.isoPullback_hom_snd
  have he : e.inv ≫ ((ι ⁻¹ᵁ W).ι ≫ q) = pullback.snd j ι ≫ q := by
    rw [← hProj, Category.assoc, e.inv_hom_id_assoc]
  let _ : Smooth (pullback.snd j ι ≫ q) := by
    rw [← he]
    infer_instance
  let _ : Smooth (pullback.snd j (pullback.fst f t) ≫ pullback.snd f t) :=
    inferInstanceAs (Smooth (pullback.snd j ι ≫ q))
  have hq : Smooth ((j ≫ f).fiberToSpecResidueField ((j ≫ f) w)) := by
    change Smooth (pullback.snd (j ≫ f) t)
    rw [← pullbackRightPullbackFstIso_inv_snd_snd]
    infer_instance
  have hs := stalk_formallySmooth_of_smooth_residue_fibre (j ≫ f) w hq
  rwa [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp,
    RingHom.FormallySmooth.respectsIso.cancel_right_isIso] at hs

end WP.AlgebraicGeometry.MarkedCurves
