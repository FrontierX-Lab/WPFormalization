import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! The actual canonical comparison on the full generated open has a
scheme-theoretic image in the original section Proj over the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {R : Type} [CommRing R]
    (p : X ⟶ Spec (CommRingCat.of R))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hu : ∀ i j, IsUnit (u i j))

private abbrev W := actualZariskiLineSectionProj_generatedOpen O u
private abbrev G := actualAffineSectionRing_grade p O u
private abbrev a := actualAffineSectionProj_generatedMap O u p hu
private abbrev q := gradedProjToCoefficients (G p O u)

/-- The original generated morphism factors through its literal kernel
subscheme, with the same projection to the original coefficient scheme. -/
theorem actualAffineSectionProj_generatedImage_factorization :
    (a p O u hu).toImage ≫ (a p O u hu).imageι = a p O u hu ∧
      (a p O u hu).toImage ≫ (a p O u hu).imageι ≫ q p O u = (W O u).ι ≫ p := by
  refine ⟨(a p O u hu).toImage_imageι, ?_⟩
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  exact actualAffineSectionProj_generatedMap_over O u p hu

/-- The closed image has exactly the original kernel ideal and the
closure of the true image of the generated open as its point set. -/
theorem actualAffineSectionProj_generatedImage_kernel_and_support [NoetherianSpace X] :
    (a p O u hu).imageι.ker = (a p O u hu).ker ∧
      Set.range (a p O u hu).imageι = closure (Set.range (a p O u hu)) := by
  let _ : NoetherianSpace ↥(W O u).toScheme :=
    (W O u).ι.isOpenEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact (a p O u hu) := inferInstance
  change (a p O u hu).ker.subschemeι.ker = (a p O u hu).ker ∧
    Set.range (a p O u hu).ker.subschemeι = closure (Set.range (a p O u hu))
  exact ⟨(a p O u hu).ker.ker_subschemeι,
    (Scheme.IdealSheafData.range_subschemeι _).trans (Scheme.Hom.support_ker _)⟩

private theorem comparison_over_isProper [IsProper p] (hW : W O u = ⊤) :
    IsProper (a p O u hu ≫ q p O u) := by
  let _ : IsIso (W O u).ι := by
    rw [hW, ← Scheme.topIso_hom]
    infer_instance
  change IsProper (actualAffineSectionProj_generatedMap O u p hu ≫
    gradedProjToCoefficients (actualAffineSectionRing_grade p O u))
  rw [actualAffineSectionProj_generatedMap_over]
  infer_instance

private theorem comparison_isProper [IsProper p] (hW : W O u = ⊤) :
    IsProper (a p O u hu) := by
  let _ : IsSeparated (q p O u) := by unfold q gradedProjToCoefficients; infer_instance
  let _ := comparison_over_isProper p O u hu hW
  exact IsProper.of_comp (a p O u hu) (q p O u)

/-- If the original proper source is generated everywhere, its comparison
is proper and its kernel subscheme has exactly its image points. -/
theorem actualAffineSectionProj_generatedImage_range_of_top [IsProper p]
    [NoetherianSpace X] (hW : W O u = ⊤) :
    IsProper (a p O u hu) ∧ Set.range (a p O u hu).imageι = Set.range (a p O u hu) := by
  let _ := comparison_isProper p O u hu hW
  have h := (actualAffineSectionProj_generatedImage_kernel_and_support p O u hu).2
  exact ⟨inferInstance, h.trans (a p O u hu).isClosedMap.isClosed_range.closure_eq⟩

/-- The map to the actual kernel subscheme is proper and surjective when
the original proper source is generated everywhere. -/
theorem actualAffineSectionProj_generatedImage_properSurjective [IsProper p]
    (hW : W O u = ⊤) : IsProper (a p O u hu).toImage ∧ Surjective (a p O u hu).toImage := by
  let f := a p O u hu
  let _ : IsProper f := comparison_isProper p O u hu hW
  let _ : IsProper (f.toImage ≫ f.imageι) :=
    f.toImage_imageι.symm ▸ (inferInstance : IsProper f)
  let _ : IsProper f.toImage := IsProper.of_comp f.toImage f.imageι
  refine ⟨inferInstance, ⟨Set.range_eq_univ.mp ?_⟩⟩
  exact f.toImage.isClosedMap.isClosed_range.closure_eq.symm.trans f.toImage.denseRange.closure_eq

/-- For a section Proj locally of finite type over the original base, the
actual closed image of an everywhere generated proper source is proper over that base. -/
theorem actualAffineSectionProj_generatedImage_isProper [IsProper p]
    [LocallyOfFiniteType (q p O u)] (hW : W O u = ⊤) :
    IsProper ((a p O u hu).imageι ≫ q p O u) := by
  let f := a p O u hu
  let _ : IsSeparated (q p O u) := by unfold q gradedProjToCoefficients; infer_instance
  let _ : Surjective f.toImage := (actualAffineSectionProj_generatedImage_properSurjective
    p O u hu hW).2
  let _ : UniversallyClosed (f.toImage ≫ f.imageι ≫ q p O u) := by
    rw [← Category.assoc, f.toImage_imageι]
    let _ := comparison_over_isProper p O u hu hW
    infer_instance
  let _ := UniversallyClosed.of_comp_surjective f.toImage (f.imageι ≫ q p O u)
  exact { }

/-- Finite generation of the literal affine section algebra suffices for
the proper image conclusion, since its degree-zero part is a quotient. -/
theorem actualAffineSectionProj_generatedImage_isProper_of_sectionRing_finiteType [IsProper p]
    [Algebra.FiniteType R (actualAffineSectionRing p O u)] (hW : W O u = ⊤) :
    IsProper ((a p O u hu).imageι ≫ q p O u) := by
  let A := actualAffineSectionRing p O u
  let H := G p O u
  let proj : A →ₐ[R] H 0 := {
    __ := GradedRing.projZeroRingHom' H
    commutes' := fun r => by
      change GradedRing.projZeroRingHom' H ((algebraMap R (H 0) r : H 0) : A) = _
      exact GradedRing.projZeroRingHom'_apply_coe H _ }
  let _ : Algebra.FiniteType R (H 0) :=
    Algebra.FiniteType.of_surjective proj (GradedRing.projZeroRingHom'_surjective H)
  let _ : IsScalarTower R (H 0) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra.FiniteType (H 0) A := Algebra.FiniteType.of_restrictScalars_finiteType R (H 0) A
  let _ : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R (H 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let _ : LocallyOfFiniteType (q p O u) :=
    inferInstanceAs (LocallyOfFiniteType (Proj.toSpecZero H ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (H 0)))))
  exact actualAffineSectionProj_generatedImage_isProper p O u hu hW

/-- A component contracted by the comparison gives a unique point of the
actual closed image. Its map to the original base is the original field test. -/
theorem actualAffineSectionProj_generatedImage_uniqueContractedPoint
    {K : Type} [Field K] {N : Scheme.{0}}
    (r : N ⟶ Spec (CommRingCat.of K)) (x : Spec (CommRingCat.of K) ⟶ N) (hx : x ≫ r = 𝟙 _)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (b : N ⟶ (W O u).toScheme) (hb : b ≫ (W O u).ι ≫ p = r ≫ y)
    (t : Spec (CommRingCat.of K) ⟶ Proj (G p O u)) (ht : r ≫ t = b ≫ a p O u hu) :
    ∃! z : Spec (CommRingCat.of K) ⟶ (a p O u hu).image,
      z ≫ (a p O u hu).imageι = t ∧ r ≫ z = b ≫ (a p O u hu).toImage ∧
        z ≫ (a p O u hu).imageι ≫ q p O u = y := by
  let f := a p O u hu
  let z := x ≫ b ≫ f.toImage
  have hz : z ≫ f.imageι = t := by
    calc
      _ = x ≫ b ≫ f := by simp only [z, Category.assoc, Scheme.Hom.toImage_imageι]
      _ = _ := by rw [← ht, ← Category.assoc, hx, Category.id_comp]
  have hz' : r ≫ z = b ≫ f.toImage := by
    apply (cancel_mono f.imageι).mp
    simpa only [Category.assoc, hz, Scheme.Hom.toImage_imageι, f] using ht
  have hf := actualAffineSectionProj_generatedMap_over O u p hu
  have hy : r ≫ (z ≫ f.imageι ≫ q p O u) = r ≫ y := by
    calc
      _ = (r ≫ z) ≫ f.imageι ≫ q p O u := (Category.assoc _ _ _).symm
      _ = b ≫ (W O u).ι ≫ p := by
        rw [hz', Category.assoc, ← Category.assoc f.toImage, Scheme.Hom.toImage_imageι]
        exact congrArg (b ≫ ·) hf
      _ = _ := hb
  have hy' : z ≫ f.imageι ≫ q p O u = y := by
    have e := congrArg (x ≫ ·) hy
    simpa only [← Category.assoc, hx, Category.id_comp] using e
  refine ⟨z, ⟨hz, hz', hy'⟩, fun z' hz₀ => ?_⟩
  exact (cancel_mono f.imageι).mp (hz₀.1.trans hz.symm)

end WP.AlgebraicGeometry
