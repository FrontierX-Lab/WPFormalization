import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1LinearComparison

/-! Native first cohomology of a genuine quasi-coherent module is computed
by its actual finite affine Čech cover, with the original ground action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev S := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj (F q M)

/-- Native scheme-module cohomology with the action of its actual affine ground ring. -/
def actualNativeAffineModuleCohomology (n : ℕ) : ModuleCat R :=
  letI := structureHasExt X
  letI : Module R ((S q M).H n) := cohomologyModule (F q M) n
  ModuleCat.of R ((S q M).H n)

private theorem affineChart_sectionLifts [M.IsQuasicoherent]
    (U : X.Opens) (hU : IsAffineOpen U)
    {I Q : AdditiveSheaves X} (i : S q M ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hT : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op U)) := by
  let f := U.ι
  let Y := U.toScheme
  let : IsAffine Y := hU
  let : HasExt (AdditiveSheaves Y) := structureHasExt Y
  let N := M.restrict f
  let G := openRestriction f
  let T := ShortComplex.mk i p w
  let hImg : f ''ᵁ ⊤ = U := by rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  rw [← hImg]
  let A := (SheafOfModules.toSheaf Y.ringCatSheaf).obj N
  let e : (G.obj (S q M)) ≅ A :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  let i' := e.inv ≫ G.map i
  let p' := G.map p
  have w' : i' ≫ p' = 0 := by
    simp only [i', p', Category.assoc, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  let S' := ShortComplex.mk i' p' w'
  let E : S' ≅ T.map G := ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
    (by simp only [S', T, i', ShortComplex.map_f, Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by simp only [S', T, p', ShortComplex.map_g, Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso E.symm (openRestriction_shortExact f T hT)
  have hZero : Subsingleton (A.H 1) := actualAffineModule_nativeH1_zero N
  intro x
  change ∃ y, S'.g.hom.app (op ⊤) y = x
  have hx : x ∈ (topSectionConnecting S' hS').ker := hZero.elim _ 0
  rw [topSectionConnecting_ker S' hS'] at hx
  exact hx

private abbrev injectiveResolution : ShortComplex (AdditiveSheaves X) :=
  ShortComplex.mk (Injective.ι (S q M)) (cokernel.π (Injective.ι (S q M)))
    (cokernel.condition (Injective.ι (S q M)))

variable [M.IsQuasicoherent] {m : ℕ} (U : Fin m → X.Opens)
  (hAffine : ∀ j, IsAffineOpen (U j)) (hCover : iSup U = ⊤)

private def additiveComparison :
    letI := structureHasExt X
    OpenCoverCechH1 (S q M) U ≃+ (S q M).H 1 := by
  let := structureHasExt X
  let T := injectiveResolution q M
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι (S q M)) }
  exact openCoverCechH1AddEquivNativeH1 T U hT
    (fun j => affineChart_sectionLifts q M (U j) (hAffine j) T.f T.g T.zero hT) hCover

private theorem additiveComparison_natural
    (φ : S q M ⟶ S q M) (a : OpenCoverCechH1 (S q M) U) :
    letI := structureHasExt X
    additiveComparison q M U hAffine hCover (openCoverCechH1Map U φ a) =
      Sheaf.H.map φ 1 (additiveComparison q M U hAffine hCover a) := by
  let := structureHasExt X
  let T := injectiveResolution q M
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι (S q M)) }
  let i := Injective.ι (S q M)
  let j := Injective.factorThru (φ ≫ i) i
  have h : i ≫ j = φ ≫ i := Injective.comp_factorThru (φ ≫ i) i
  let m : T ⟶ T := ⟨φ, j, cokernel.map i i φ j h, h.symm, (cokernel.π_desc _ _ _).symm⟩
  let hLift (j : Fin _) :=
    affineChart_sectionLifts q M (U j) (hAffine j) T.f T.g T.zero hT
  exact openCoverCechH1AddEquivNativeH1_naturality U m hT hT hLift hLift hCover a

/-- The actual affine Čech comparison for a quasi-coherent module is
linear over the original ground ring. -/
def actualAffineModuleCechH1LinearEquivNative :
    OpenCoverLinearCechH1 (F q M) U ≃ₗ[R] actualNativeAffineModuleCohomology q M 1 := by
  letI := structureHasExt X
  let a := openCoverLinearCechH1AddEquiv (F q M) U
  let b := additiveComparison q M U hAffine hCover
  refine { __ := a.trans b, map_smul' := ?_ }
  intro r x
  change b (a (r • x)) = Sheaf.H.map (coefficientAction (F q M) r) 1 (b (a x))
  rw [openCoverLinearCechH1AddEquiv_smul]
  exact additiveComparison_natural q M U hAffine hCover (coefficientAction (F q M) r) (a x)

end WP.AlgebraicGeometry.AffineH1
