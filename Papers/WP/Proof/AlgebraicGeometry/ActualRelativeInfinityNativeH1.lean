import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityFunctionalGluing
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenStructureSheafH1Lifting

/-! Actual derived cohomology of the degree-one line on the original relative projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.RelativeP1 WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.ProjectiveH1

/-- Locally replacing the actual kernel by the affine structure sheaf supplies
lifts of the original quotient sections without changing its middle sheaf. -/
theorem affineChart_surjective_of_kernel_restrictionIso {R : CommRingCat.{0}} {Y : Scheme.{0}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f]
    {F I Q : AdditiveSheaves Y} (e₀ : (openRestriction f).obj F ≅ structureAb (Spec R))
    (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op (f ''ᵁ ⊤))) := by
  let G := openRestriction f
  let S := ShortComplex.mk i p w
  let e := e₀ ≪≫ structureTildeIso R
  let j := e.inv ≫ G.map i
  let q := G.map p
  have w' : j ≫ q = 0 := by
    simp only [j, q, Category.assoc, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  let T := ShortComplex.mk j q w'
  let E : T ≅ S.map G := ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
    (by simp only [T, S, j, ShortComplex.map_f, Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by simp only [T, S, q, ShortComplex.map_g, Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hT := ShortComplex.shortExact_of_iso E.symm (openRestriction_shortExact f S hS)
  exact global_surjective_of_tilde_kernel (ModuleCat.of R R) j q w' hT

end WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

private abbrev L := Line K R ρ
private abbrev I := ideal (chartMark K R ρ true 0)

/-- The underlying additive sheaf of the genuine Hom from the infinity ideal to the structure
sheaf. -/
abbrev originalInfinityPositiveAdditiveSheaf : AdditiveSheaves (L K R ρ) :=
  (SheafOfModules.toSheaf (L K R ρ).ringCatSheaf).obj
    (homSheaf (L K R ρ) (I K R ρ) (unit (L K R ρ)))

private theorem originalInfinityPositive_openRestrictionIso (b : Bool)
    (a : unit (Spec (CommRingCat.of (Polynomial R))) ≅
      (Scheme.Modules.pullback (polynomialChart K R ρ b)).obj (I K R ρ)) :
    Nonempty ((openRestriction (polynomialChart K R ρ b)).obj
      (originalInfinityPositiveAdditiveSheaf K R ρ) ≅
        structureAb (Spec (CommRingCat.of (Polynomial R)))) := by
  let Y := Spec (CommRingCat.of (Polynomial R))
  let f := polynomialChart K R ρ b
  let M := I K R ρ
  let N := unit (L K R ρ)
  let k := (Scheme.Modules.restrictFunctorIsoPullback f).app M ≪≫ a.symm
  let e := Restriction.restrictionIso f M N ≪≫ unitSourceIso Y k (N.restrict f) ≪≫
    Scheme.Modules.restrictUnitIso f
  exact ⟨(SheafOfModules.toSheaf Y.ringCatSheaf).mapIso e⟩

/-- The actual Ext-defined first cohomology of the real positive infinity line vanishes.
The proof applies over every coefficient ring. -/
theorem originalInfinityPositive_native_H1_subsingleton :
    letI := structureHasExt (L K R ρ)
    Subsingleton ((originalInfinityPositiveAdditiveSheaf K R ρ).H 1) := by
  let X := L K R ρ
  let := structureHasExt X
  let F := originalInfinityPositiveAdditiveSheaf K R ρ
  let i : F ⟶ Injective.under F := Injective.ι F
  let p := cokernel.π i
  let T := ShortComplex.mk i p (cokernel.condition i)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let f := polynomialChart K R ρ
  let U (b : Bool) := (f b) ''ᵁ ⊤
  have hCover : iSup U = ⊤ := by
    simp only [U,Scheme.Hom.image_top_eq_opensRange]
    exact (twoChartCover K R ρ).iSup_opensRange
  obtain ⟨a,_,_,_⟩ := exists_originalInfinityFunctional_degreeOne_coordinates K R ρ
  have hSplit (z : F.obj.obj (op (U false ⊓ U true))) :
      ∃ a₀ : F.obj.obj (op (U false)), ∃ a₁ : F.obj.obj (op (U true)),
        abRes F inf_le_right a₁ - abRes F inf_le_left a₀ = z :=
    originalInfinityFunctional_overlap_difference K R ρ z
  apply subsingleton_H1_of_global_surjective T hT
  refine global_surjective_of_two_open_charts U hCover hSplit i p (cokernel.condition i) hT ?_
  intro b
  obtain ⟨e⟩ := originalInfinityPositive_openRestrictionIso K R ρ b (a b)
  exact affineChart_surjective_of_kernel_restrictionIso (f b) e i p (cokernel.condition i) hT

end WP.AlgebraicGeometry.MarkedCurves
