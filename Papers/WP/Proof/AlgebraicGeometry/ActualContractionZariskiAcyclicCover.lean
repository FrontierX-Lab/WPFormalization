import Papers.WP.Proof.AlgebraicGeometry.ActualContractionAffineCohomologyDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! Real affine open covers for the native cohomology of a proper contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private def contractionCohomologyStatement {E X Z : Scheme.{0}} (c : E ⟶ X) (u : Z ⟶ X) : Prop :=
  IsIso (pullback.snd c u).appTop ∧
    (letI := structureHasExt (pullback c u); Subsingleton ((structureAb (pullback c u)).H 1))

/-- A flat refinement retains the same actual acyclicity condition. -/
theorem ActualContractionAcyclicChart.precomp
    {E X A T : Scheme.{0}} {c : E ⟶ X} {a : A ⟶ X} (H : ActualContractionAcyclicChart c a)
    (j : T ⟶ A) [Flat j] : ActualContractionAcyclicChart c (j ≫ a) := by
  intro Z _ i _
  exact Eq.mp (congrArg (contractionCohomologyStatement c) (Category.assoc i j a)) (H (i ≫ j))

/-- Acyclic chart data descends across an actual Cartesian change of the
contraction target, with the same affine refinements. -/
theorem ActualContractionAcyclicChart.of_cartesianTarget
    {E X A T P : Scheme.{0}} {c : E ⟶ X} {a : A ⟶ X} {d : P ⟶ A} {j : P ⟶ E}
    {b : T ⟶ A} (C : IsPullback j d c a) (H : ActualContractionAcyclicChart c (b ≫ a)) :
    ActualContractionAcyclicChart d b := by
  intro Z _ i _
  let h := (IsPullback.of_hasPullback d (i ≫ b)).paste_horiz C
  let e := h.isoPullback
  have hx := Eq.mp (congrArg (contractionCohomologyStatement c) (Category.assoc i b a).symm) (H i)
  constructor
  · have hs := congrArg Scheme.Hom.appTop h.isoPullback_hom_snd
    rw [Scheme.Hom.comp_appTop] at hs
    have := hx.1
    exact hs ▸ inferInstanceAs (IsIso ((pullback.snd c ((i ≫ b) ≫ a)).appTop ≫ e.hom.appTop))
  · exact (nativeStructureCohomologyAddIso e 1).toEquiv.subsingleton_congr.mp hx.2

/-- The affine open carries an actual affine faithfully flat chart for
this original contraction. -/
def ActualContractionAcyclicAffineOpen {E X : Scheme.{0}} (c : E ⟶ X) (U : X.Opens) : Prop :=
  IsAffineOpen U ∧ ∃ (A : Scheme.{0}) (a : A ⟶ U.toScheme), IsAffine A ∧ Flat a ∧ Surjective a ∧
    ActualContractionAcyclicChart c (a ≫ U.ι)

/-- The acyclic affine-open charts need only a separated structural map.
Both affine neighbourhoods can be taken over one affine open of its actual base. -/
theorem exists_actualContractionAcyclicAffineOpen_at_relative
    {E X S : Scheme.{0}} (c : E ⟶ X) (f : X ⟶ S) [IsSeparated f]
    (H : ∀ x : X, ∃ (A : Scheme.{0}) (a : A ⟶ X) (z : A),
      a z = x ∧ IsAffine A ∧ Etale a ∧ ActualContractionAcyclicChart c a)
    (x : X) : ∃ U : X.Opens, x ∈ U ∧ ActualContractionAcyclicAffineOpen c U := by
  obtain ⟨A,a,z,hz,_,ha,hA⟩ := H x
  obtain ⟨V,hV,hxV,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (show f x ∈ (⊤ : S.Opens) from Set.mem_univ _)
  have hzV : z ∈ (a ≫ f) ⁻¹ᵁ V := by
    change f (a z) ∈ V
    rwa [hz]
  obtain ⟨B,hB,hzB,hBV⟩ := exists_isAffineOpen_mem_and_subset hzV
  let b := B.ι ≫ a
  let _ : Etale a := ha
  let _ : Etale b := inferInstanceAs (Etale (B.ι ≫ a))
  have hbX : b ⟨z,hzB⟩ = x := hz
  have hbV : Set.range (b ≫ f) ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨(a ≫ f) y.val,hBV y.property⟩,rfl⟩
  let Vᵦ : X.Opens := ⟨Set.range b, by
    rw [← Set.image_univ]
    exact b.isOpenMap _ isOpen_univ⟩
  obtain ⟨U,hU,hxU,hSub⟩ := exists_isAffineOpen_mem_and_subset (U := Vᵦ ⊓ f ⁻¹ᵁ V)
    (show x ∈ Vᵦ ⊓ f ⁻¹ᵁ V from ⟨⟨⟨z,hzB⟩,hbX⟩,hxV⟩)
  have hUV : Set.range (U.ι ≫ f) ⊆ Set.range V.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨f y.val,(hSub y.property).2⟩,rfl⟩
  let aV := IsOpenImmersion.lift V.ι (b ≫ f) hbV
  let uV := IsOpenImmersion.lift V.ι (U.ι ≫ f) hUV
  have haV : aV ≫ V.ι = b ≫ f := IsOpenImmersion.lift_fac _ _ _
  have huV : uV ≫ V.ι = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  let _ : IsAffine B.toScheme := hB
  let _ : IsAffine V.toScheme := hV
  let _ : IsAffine U.toScheme := hU
  have hSquare : IsPullback (pullback.fst aV uV) (pullback.snd aV uV)
      (b ≫ f) (U.ι ≫ f) := by
    rw [← haV,← huV]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono aV uV V.ι)
  let _ : IsAffine (pullback (b ≫ f) (U.ι ≫ f)) :=
    (IsAffine.iff_of_isIso hSquare.isoPullback.hom).mp inferInstance
  let _ : IsAffine (pullback b U.ι) := isAffine_of_isAffineHom (pullback.mapDesc b U.ι f)
  let j := pullback.fst b U.ι
  let a' := pullback.snd b U.ι
  have hSurj : Surjective a' := by
    constructor
    intro y
    obtain ⟨v,hv⟩ := (hSub y.property).1
    exact (Scheme.Pullback.exists_preimage_pullback (f := b) (g := U.ι) v y hv).imp
      (fun _ h => h.2)
  refine ⟨U,hxU,hU,_,a',inferInstance,inferInstance,hSurj,?_⟩
  rw [← pullback.condition (f := b) (g := U.ι)]
  exact ActualContractionAcyclicChart.precomp (hA.precomp B.ι) j

/-- The original acyclic affine opens cover the original target of the
contraction whenever actual affine étale charts cover it. -/
theorem exists_actualContractionAcyclicAffineOpen_at
    {E X S : Scheme.{0}} [IsAffine S] (c : E ⟶ X) (f : X ⟶ S) [IsSeparated f]
    (H : ∀ x : X, ∃ (A : Scheme.{0}) (a : A ⟶ X) (z : A),
      a z = x ∧ IsAffine A ∧ Etale a ∧ ActualContractionAcyclicChart c a)
    (x : X) : ∃ U : X.Opens, x ∈ U ∧ ActualContractionAcyclicAffineOpen c U :=
  exists_actualContractionAcyclicAffineOpen_at_relative c f H x

/-- Every smaller affine open carries the same actual acyclic chart after
base change along its original open inclusion. -/
theorem ActualContractionAcyclicAffineOpen.mono_affine
    {E X : Scheme.{0}} {c : E ⟶ X} {U V : X.Opens} (H : ActualContractionAcyclicAffineOpen c U)
    (hVU : V ≤ U) (hV : IsAffineOpen V) : ActualContractionAcyclicAffineOpen c V := by
  obtain ⟨hU, A, a, hA, hFlat, hSurj, h⟩ := H
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine A := hA
  let : Flat a := hFlat
  let : Surjective a := hSurj
  let b := X.homOfLE hVU
  let j := pullback.fst a b
  let a' := pullback.snd a b
  refine ⟨hV, _, a', inferInstance, inferInstance, inferInstance, ?_⟩
  have w := (IsPullback.of_hasPullback a b).w_assoc U.ι
  change j ≫ a ≫ U.ι = a' ≫ (X.homOfLE hVU) ≫ U.ι at w
  rw [Scheme.homOfLE_ι] at w
  intro Z _ i _
  have h' := h (i ≫ j)
  have w' : (i ≫ j) ≫ (a ≫ U.ι) = i ≫ a' ≫ V.ι :=
    (Category.assoc i j (a ≫ U.ι)).trans (congrArg (i ≫ ·) w)
  exact Eq.mp (congrArg (contractionCohomologyStatement c) w') h'

/-- On every original acyclic affine open, the actual contraction induces
an isomorphism on its sections and the preimage has vanishing native H¹. -/
theorem ActualContractionAcyclicAffineOpen.cohomology
    {E X : Scheme.{0}} {c : E ⟶ X} [IsProper c] {U : X.Opens} (H : ActualContractionAcyclicAffineOpen c U) :
    IsIso (c.app U) ∧
      (letI := structureHasExt (c ⁻¹ᵁ U).toScheme; Subsingleton ((structureAb (c ⁻¹ᵁ U).toScheme).H 1)) := by
  obtain ⟨hU, A, a, hA, hFlat, hSurj, h⟩ := H
  let : IsAffine U.toScheme := hU
  let : IsAffine A := hA
  let : Flat a := hFlat
  let : Surjective a := hSurj
  let d := c ∣_ U
  let : IsProper d := MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict c U).flip inferInstance
  let : CompactSpace (c ⁻¹ᵁ U).toScheme := QuasiCompact.compactSpace_of_compactSpace d
  let : (c ⁻¹ᵁ U).toScheme.IsSeparated := ⟨by
    rw [← terminal.comp_from d]
    infer_instance⟩
  have hC : ActualContractionAcyclicChart d a := h.of_cartesianTarget (isPullback_morphismRestrict c U).flip
  refine ⟨?_, actualContraction_structureH1_subsingleton_of_faithfullyFlatChart d a hC⟩
  have h₀ := actualContraction_appTop_isIso_of_affineFaithfullyFlatChart d a hC
  change IsIso (c ∣_ U).appTop at h₀
  rw [morphismRestrict_appTop] at h₀
  have hc : IsIso (c.app (U.ι ''ᵁ ⊤)) := IsIso.of_isIso_comp_right _
    (E.presheaf.map (eqToHom (image_morphismRestrict_preimage c U ⊤)).op)
  exact Eq.mp (congrArg (fun V : X.Opens => IsIso (c.app V))
    ((Scheme.Hom.image_top_eq_opensRange U.ι).trans (Scheme.Opens.opensRange_ι U))) hc

end WP.AlgebraicGeometry.MarkedCurves
