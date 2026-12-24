import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1Comparison

/-! Actual finite open-cover comparison when the covering opens have zero native H¹. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

open ProjectiveH1

/-- The original quotient sheaf over an actual open lifts sections
whenever the open's native structure-sheaf H¹ vanishes. -/
theorem actualOpenChart_surjective_of_structureH1_zero
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (hZero : letI := structureHasExt X; Subsingleton ((structureAb X).H 1))
    {I Q : AdditiveSheaves Y} (i : structureAb Y ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op (f ''ᵁ ⊤))) := by
  let : HasExt (AdditiveSheaves X) := structureHasExt X
  let G := openRestriction f
  let S := ShortComplex.mk i p w
  let e := openRestriction_structureIso f
  let i' := e.inv ≫ G.map i
  let p' := G.map p
  have w' : i' ≫ p' = 0 := by
    simp only [i', p', Category.assoc, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  let T := ShortComplex.mk i' p' w'
  let E : T ≅ S.map G := ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
    (by simp only [T, S, i', ShortComplex.map_f, Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by simp only [T, S, p', ShortComplex.map_g, Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hT : T.ShortExact := ShortComplex.shortExact_of_iso E.symm (openRestriction_shortExact f S hS)
  intro x
  change ∃ y, T.g.hom.app (op ⊤) y = x
  have hx : x ∈ (topSectionConnecting T hT).ker := hZero.elim _ 0
  rw [topSectionConnecting_ker T hT] at hx
  exact hx

private theorem actualAcyclicCover_sectionLifts {X : Scheme.{0}} {n : ℕ} (U : Fin n → X.Opens)
    (hAcyclic : ∀ j, letI := structureHasExt (U j).toScheme; Subsingleton ((structureAb (U j).toScheme).H 1))
    {I Q : AdditiveSheaves X} (i : structureAb X ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) (j : Fin n) :
    Function.Surjective (p.hom.app (op (U j))) := by
  let f := (U j).ι
  have h : f ''ᵁ ⊤ = U j := by rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  rw [← h]
  exact actualOpenChart_surjective_of_structureH1_zero f (hAcyclic j) i p w hS

private abbrev structureResolution (X : Scheme.{0}) : ShortComplex (AdditiveSheaves X) :=
  ShortComplex.mk (Injective.ι (structureAb X)) (cokernel.π (Injective.ι (structureAb X)))
    (cokernel.condition (Injective.ι (structureAb X)))

/-- Native H¹ is the actual Čech group of an open cover on which the
native structure-sheaf H¹ vanishes. -/
def actualAcyclicCoverCechAddEquivStructureH1 {X : Scheme.{0}} {n : ℕ} (U : Fin n → X.Opens)
    (hAcyclic : ∀ j, letI := structureHasExt (U j).toScheme; Subsingleton ((structureAb (U j).toScheme).H 1))
    (hCover : iSup U = ⊤) :
    letI := structureHasExt X
    OpenCoverCechH1 (structureAb X) U ≃+ (structureAb X).H 1 := by
  let := structureHasExt X
  let T := structureResolution X
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι (structureAb X)) }
  exact openCoverCechH1AddEquivNativeH1 T U hT
    (actualAcyclicCover_sectionLifts U hAcyclic T.f T.g T.zero hT) hCover

/-- The comparison on actual acyclic opens intertwines the real additive
endomorphism of the structure sheaf. -/
theorem actualAcyclicCoverCechAddEquivStructureH1_naturality
    {X : Scheme.{0}} {n : ℕ} (U : Fin n → X.Opens)
    (hAcyclic : ∀ j, letI := structureHasExt (U j).toScheme; Subsingleton ((structureAb (U j).toScheme).H 1))
    (hCover : iSup U = ⊤)
    (φ : structureAb X ⟶ structureAb X) (a : OpenCoverCechH1 (structureAb X) U) :
    letI := structureHasExt X
    actualAcyclicCoverCechAddEquivStructureH1 U hAcyclic hCover (openCoverCechH1Map U φ a) =
      Sheaf.H.map φ 1 (actualAcyclicCoverCechAddEquivStructureH1 U hAcyclic hCover a) := by
  let := structureHasExt X
  let T := structureResolution X
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι (structureAb X)) }
  let i := Injective.ι (structureAb X)
  let j := Injective.factorThru (φ ≫ i) i
  have h : i ≫ j = φ ≫ i := Injective.comp_factorThru (φ ≫ i) i
  let m : T ⟶ T := ⟨φ, j, cokernel.map i i φ j h, h.symm, (cokernel.π_desc _ _ _).symm⟩
  let hLift := actualAcyclicCover_sectionLifts U hAcyclic T.f T.g T.zero hT
  exact openCoverCechH1AddEquivNativeH1_naturality U m hT hT hLift hLift hCover a

end WP.AlgebraicGeometry.AffineH1
