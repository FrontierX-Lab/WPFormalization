import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientFinitelyPresentedAffineModels
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! Each actual affine chart in a finite smooth affine cover is the
literal base change of a smooth chart over one coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {X : Scheme.{0}}

private theorem affineGround_comp_constantsSpec [IsAffine X] (r : X ⟶ Spec (CommRingCat.of R)) :
    X.isoSpec.hom ≫ Spec.map (constants r) = r := by
  rw [constants, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
    Category.assoc]
  change r ≫ (Spec (CommRingCat.of R)).toSpecΓ ≫
    Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = r
  rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem affineChart_scalarModel {B C : Type} [CommRing B] [CommRing C]
    [Algebra B R] [Algebra B C] [IsAffine X] (g : X ⟶ Spec (CommRingCat.of R))
    (θ : let _ : Algebra R Γ(X, ⊤) := groundAlgebra g; R ⊗[B] C ≃ₐ[R] Γ(X, ⊤)) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap B C))
    let y := Spec.map (CommRingCat.ofHom (algebraMap B R))
    ∃ e : X ≅ pullback p y, e.hom ≫ pullback.snd p y = g := by
  intro p y
  let _ : Algebra R Γ(X, ⊤) := groundAlgebra g
  let μ := (pullbackSymmetry p y) ≪≫ pullbackSpecIso B R C
  let E := X.isoSpec ≪≫ Scheme.Spec.mapIso θ.toRingEquiv.toCommRingCatIso.op ≪≫ μ.symm
  refine ⟨E, ?_⟩
  have hμ : μ.inv ≫ pullback.snd p y =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[B] C))) := by
    change ((pullbackSpecIso B R C).inv ≫ (pullbackSymmetry p y).inv) ≫
      pullback.snd p y = _
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']
  change (X.isoSpec.hom ≫ Spec.map θ.toRingEquiv.toCommRingCatIso.hom ≫ μ.inv) ≫
    pullback.snd p y = g
  rw [Category.assoc, Category.assoc, hμ, ← Spec.map_comp]
  have hMap : CommRingCat.ofHom (algebraMap R (R ⊗[B] C)) ≫
      θ.toRingEquiv.toCommRingCatIso.hom = constants (g) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    exact θ.commutes k
  rw [hMap]
  exact affineGround_comp_constantsSpec g

/-- An affine original smooth scheme over a field-algebra base has an
affine smooth model over a finite coefficient subalgebra. -/
theorem exists_actualSmoothAffineFiniteCoefficientSchemeModel [IsAffine X]
    (g : X ⟶ Spec (CommRingCat.of R)) [Smooth g] :
    ∃ (s : Finset R) (Y : Scheme.{0}) (p : Y ⟶
        Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s))),
      IsAffine Y ∧ Smooth p ∧
        ∃ e : X ≅ pullback p (Spec.map (CommRingCat.ofHom
            (algebraMap (affineFiniteCoefficientAlgebra K R s) R))),
          e.hom ≫ pullback.snd _ _ = g := by
  let _ : Algebra R Γ(X, ⊤) := groundAlgebra g
  have h : Smooth (X.isoSpec.hom ≫ Spec.map (constants g)) := by
    rw [affineGround_comp_constantsSpec]
    infer_instance
  have hm := (MorphismProperty.cancel_left_of_respectsIso @Smooth X.isoSpec.hom
    (Spec.map (constants g))).mp h
  let _ : Algebra.Smooth R Γ(X, ⊤) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hm)
  obtain ⟨s, ⟨M⟩⟩ := exists_smoothAffineCoefficientModel (K := K) (R := R)
    (A := ↥Γ(X, ⊤))
  let _ : CommRing M.ring := M.commRing
  let _ : Algebra (affineFiniteCoefficientAlgebra K R s) M.ring := M.algebra
  let p := Spec.map (CommRingCat.ofHom (algebraMap (affineFiniteCoefficientAlgebra K R s) M.ring))
  have hSmooth : Smooth p :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr M.smooth)
  exact ⟨s, _, p, inferInstance, hSmooth, affineChart_scalarModel g M.geometry⟩

/-- Each affine chart of the actual smooth quasi-compact family has
a smooth model over the same finite coefficient stage, preserving its
literal morphism to the original affine base. -/
theorem actualSmoothAffineCover_models_over_common_finiteCoefficients
    (q : X ⟶ Spec (CommRingCat.of R)) [Smooth q] [QuasiCompact q] :
    ∃ (s : Finset R) (U : X.OpenCover.{0}), Finite U.I₀ ∧
      ∀ i : U.I₀, ∃ (Y : Scheme.{0}) (p : Y ⟶
          Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s))),
        IsAffine Y ∧ Smooth p ∧
          ∃ e : U.X i ≅ pullback p (Spec.map (CommRingCat.ofHom
              (algebraMap (affineFiniteCoefficientAlgebra K R s) R))),
            e.hom ≫ pullback.snd _ _ = U.f i ≫ q := by
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let U := X.affineCover.finiteSubcover
  let A (i : U.I₀) := Γ(U.X i, ⊤)
  let r (i : U.I₀) := U.f i ≫ q
  let _ (i : U.I₀) : CommRing (A i) := inferInstanceAs (CommRing Γ(U.X i, ⊤))
  let _ (i : U.I₀) : Algebra R (A i) := groundAlgebra (r i)
  let _ (i : U.I₀) : IsAffine (U.X i) := by
    dsimp [U]
    infer_instance
  let _ (i : U.I₀) : Algebra.Smooth R (A i) := by
    have h : Smooth ((U.X i).isoSpec.hom ≫ Spec.map (constants (r i))) := by
      rw [affineGround_comp_constantsSpec]
      exact inferInstanceAs (Smooth (U.f i ≫ q))
    have h₂ := (MorphismProperty.cancel_left_of_respectsIso @Smooth (U.X i).isoSpec.hom
      (Spec.map (constants (r i)))).mp h
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h₂)
  let : Fintype U.I₀ := Fintype.ofFinite _
  obtain ⟨s, hModels⟩ := exists_common_smoothAffineCoefficientModel (K := K) (R := R)
    (fun i => ↥(A i))
  let B := affineFiniteCoefficientAlgebra K R s
  refine ⟨s, U, inferInstance, fun i => ?_⟩
  obtain ⟨M⟩ := hModels i
  let C := M.ring
  let : CommRing C := M.commRing
  let : Algebra B C := M.algebra
  let p := Spec.map (CommRingCat.ofHom (algebraMap B C))
  have hSmooth : Smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr M.smooth)
  exact ⟨_, p, inferInstance, hSmooth, affineChart_scalarModel (r i) M.geometry⟩

/-- Each affine chart of the actual finitely presented quasi-compact scheme has
a finitely presented model over the same finite coefficient stage, preserving its
literal morphism to the original affine base. -/
theorem actualFinitelyPresentedAffineCover_models_over_common_finiteCoefficients
    (q : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation q] [QuasiCompact q] :
    ∃ (s : Finset R) (U : X.OpenCover.{0}), Finite U.I₀ ∧
      ∀ i : U.I₀, ∃ (Y : Scheme.{0}) (p : Y ⟶
          Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K R s))),
        IsAffine Y ∧ LocallyOfFinitePresentation p ∧
          ∃ e : U.X i ≅ pullback p (Spec.map (CommRingCat.ofHom
              (algebraMap (affineFiniteCoefficientAlgebra K R s) R))),
            e.hom ≫ pullback.snd _ _ = U.f i ≫ q := by
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let U := X.affineCover.finiteSubcover
  let A (i : U.I₀) := Γ(U.X i, ⊤)
  let r (i : U.I₀) := U.f i ≫ q
  let _ (i : U.I₀) : CommRing (A i) := inferInstanceAs (CommRing Γ(U.X i, ⊤))
  let _ (i : U.I₀) : Algebra R (A i) := groundAlgebra (r i)
  let _ (i : U.I₀) : IsAffine (U.X i) := by
    dsimp [U]
    infer_instance
  let _ (i : U.I₀) : Algebra.FinitePresentation R (A i) := by
    have h : LocallyOfFinitePresentation ((U.X i).isoSpec.hom ≫ Spec.map (constants (r i))) := by
      rw [affineGround_comp_constantsSpec]
      exact inferInstanceAs (LocallyOfFinitePresentation (U.f i ≫ q))
    have h₂ := (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
      (U.X i).isoSpec.hom (Spec.map (constants (r i)))).mp h
    exact RingHom.finitePresentation_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp h₂)
  let : Fintype U.I₀ := Fintype.ofFinite _
  obtain ⟨s, hModels⟩ := exists_common_finitelyPresentedAffineCoefficientModel (K := K) (R := R)
    (fun i => ↥(A i))
  let B := affineFiniteCoefficientAlgebra K R s
  refine ⟨s, U, inferInstance, fun i => ?_⟩
  obtain ⟨M⟩ := hModels i
  let C := M.ring
  let : CommRing C := M.commRing
  let : Algebra B C := M.algebra
  let p := Spec.map (CommRingCat.ofHom (algebraMap B C))
  have hFP : LocallyOfFinitePresentation p :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr M.finitePresentation)
  exact ⟨_, p, inferInstance, hFP, affineChart_scalarModel (r i) M.geometry⟩

end WP.AlgebraicGeometry.MarkedCurves
