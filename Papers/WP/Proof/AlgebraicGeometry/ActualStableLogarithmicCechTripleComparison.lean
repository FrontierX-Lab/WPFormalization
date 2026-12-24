import Papers.WP.Proof.AlgebraicGeometry.ActualStableCechTripleScalarFamilies
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIsoComposition

/-! The actual logarithmic section comparisons on the three pair
projections of the original triple affine overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem compositeThroughRingEquiv
    {A B C X Y Z : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing X] [CommRing Y] [CommRing Z]
    (e₁ : A ≃+* X) (e₂ : B ≃+* Y) (e₃ : C ≃+* Z)
    (a : Y →+* X) (b : Z →+* Y) (c : Z →+* X) (h : a.comp b = c) :
    (e₁.symm.toRingHom.comp (a.comp e₂.toRingHom)).comp
        (e₂.symm.toRingHom.comp (b.comp e₃.toRingHom)) =
      e₁.symm.toRingHom.comp (c.comp e₃.toRingHom) := by
  ext z
  change e₁.symm (a (e₂ (e₂.symm (b (e₃ z))))) = e₁.symm (c (e₃ z))
  rw [RingEquiv.apply_symm_apply]
  exact congrArg e₁.symm (DFunLike.congr_fun h (e₃ z))

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  [IsLocallyNoetherian (Spec (CommRingCat.of (S ⊗[R] (S ⊗[R] S))))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S
local notation "A" => actualStableLogarithmicFiniteFrameSectionAlgebra F

local instance : IsLocallyNoetherian (Spec (CommRingCat.of T₂)) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of T₁)))
local instance : IsLocallyNoetherian (Spec (CommRingCat.of T₃)) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of T₁)))

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev left := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev right := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))

private abbrev F₁ := cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap S T₁)))
private abbrev F₂ := cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap S T₂)))
private abbrev F₃ := cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap S T₃)))

private abbrev b₁ := actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := T₁) F
private abbrev b₂ := actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := T₂) F
private abbrev b₃ := actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := T₃) F

variable (a : cartesianStableFamily F (left (R := R) (S := S)) ≅
    cartesianStableFamily F (right (R := R) (S := S)))

private abbrev t₁₂ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  (R := T₁) (F := F₂ (R := R) F) (H := F₁ (R := R) F)
  (actualStableCechTripleScalarIso₁₂ F a).hom
private abbrev t₂₃ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  (R := T₁) (F := F₃ (R := R) F) (H := F₂ (R := R) F)
  (actualStableCechTripleScalarIso₂₃ F a).hom
private abbrev t₁₃ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  (R := T₁) (F := F₃ (R := R) F) (H := F₁ (R := R) F)
  (actualStableCechTripleScalarIso₁₃ F a).hom

/-- The actual section-ring transport on the first two base legs of the triple overlap. -/
def actualStableLogarithmicTripleComparison₁₂ : (T₂ ⊗[S] A) →+* (T₁ ⊗[S] A) :=
  (b₁ (R := R) F).symm.toRingEquiv.toRingHom.comp
    ((t₁₂ (R := R) F a).comp (b₂ (R := R) F).toRingEquiv.toRingHom)

/-- The actual section-ring transport on the last two base legs of the triple overlap. -/
def actualStableLogarithmicTripleComparison₂₃ : (T₃ ⊗[S] A) →+* (T₂ ⊗[S] A) :=
  (b₂ (R := R) F).symm.toRingEquiv.toRingHom.comp
    ((t₂₃ (R := R) F a).comp (b₃ (R := R) F).toRingEquiv.toRingHom)

/-- The actual section-ring transport on the first and last base legs of the triple overlap. -/
def actualStableLogarithmicTripleComparison₁₃ : (T₃ ⊗[S] A) →+* (T₁ ⊗[S] A) :=
  (b₁ (R := R) F).symm.toRingEquiv.toRingHom.comp
    ((t₁₃ (R := R) F a).comp (b₃ (R := R) F).toRingEquiv.toRingHom)

omit [Module.Flat R S] [IsLocallyNoetherian (Spec (CommRingCat.of S))] in
private theorem tripleFamilySectionAlgebra_comp
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    (t₁₂ (R := R) F a).comp (t₂₃ (R := R) F a) = t₁₃ (R := R) F a := by
  let c₁₂ := actualStableCechTripleScalarIso₁₂ F a
  let c₂₃ := actualStableCechTripleScalarIso₂₃ F a
  let c₁₃ := actualStableCechTripleScalarIso₁₃ F a
  have hGeom : c₁₂.hom.trans c₂₃.hom = c₁₃.hom :=
    congrArg CategoryTheory.Iso.hom (actualStableCechTripleScalarIso_comp F a h)
  have h₀ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback_comp
    (R := T₁) (F := F₃ (R := R) F) (H := F₂ (R := R) F) (J := F₁ (R := R) F)
    c₂₃.hom c₁₂.hom
  exact h₀.trans (congrArg (fun c => actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
    (R := T₁) (F := F₃ (R := R) F) (H := F₁ (R := R) F) c) hGeom)

/-- The three original logarithmic section-ring comparisons satisfy the
triangle equation on the actual triple affine ground. -/
theorem actualStableLogarithmicTripleComparison_comp
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    (actualStableLogarithmicTripleComparison₁₂ F a).comp
      (actualStableLogarithmicTripleComparison₂₃ F a) =
      actualStableLogarithmicTripleComparison₁₃ F a := by
  exact compositeThroughRingEquiv (b₁ (R := R) F).toRingEquiv (b₂ (R := R) F).toRingEquiv
    (b₃ (R := R) F).toRingEquiv (t₁₂ (R := R) F a) (t₂₃ (R := R) F a)
    (t₁₃ (R := R) F a) (tripleFamilySectionAlgebra_comp F a h)

private abbrev s₁₂ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  (R := T₁) (F := F₁ (R := R) F) (H := F₂ (R := R) F)
  (actualStableCechTripleScalarIso₁₂ F a).inv
private abbrev s₂₃ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  (R := T₁) (F := F₂ (R := R) F) (H := F₃ (R := R) F)
  (actualStableCechTripleScalarIso₂₃ F a).inv
private abbrev s₁₃ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
  (R := T₁) (F := F₁ (R := R) F) (H := F₃ (R := R) F)
  (actualStableCechTripleScalarIso₁₃ F a).inv

/-- The actual original first pair transports sections from the first to the middle ground. -/
def actualStableLogarithmicTripleForwardComparison₁₂ : (T₁ ⊗[S] A) →+* (T₂ ⊗[S] A) :=
  (b₂ (R := R) F).symm.toRingEquiv.toRingHom.comp
    ((s₁₂ (R := R) F a).comp (b₁ (R := R) F).toRingEquiv.toRingHom)

/-- The actual original last pair transports sections from the middle to the last ground. -/
def actualStableLogarithmicTripleForwardComparison₂₃ : (T₂ ⊗[S] A) →+* (T₃ ⊗[S] A) :=
  (b₃ (R := R) F).symm.toRingEquiv.toRingHom.comp
    ((s₂₃ (R := R) F a).comp (b₂ (R := R) F).toRingEquiv.toRingHom)

/-- The actual original outer pair transports sections from the first to the last ground. -/
def actualStableLogarithmicTripleForwardComparison₁₃ : (T₁ ⊗[S] A) →+* (T₃ ⊗[S] A) :=
  (b₃ (R := R) F).symm.toRingEquiv.toRingHom.comp
    ((s₁₃ (R := R) F a).comp (b₁ (R := R) F).toRingEquiv.toRingHom)

omit [Module.Flat R S] [IsLocallyNoetherian (Spec (CommRingCat.of S))] in
private theorem tripleFamilySectionAlgebra_forward_comp
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    (s₂₃ (R := R) F a).comp (s₁₂ (R := R) F a) = s₁₃ (R := R) F a := by
  let c₁₂ := actualStableCechTripleScalarIso₁₂ F a
  let c₂₃ := actualStableCechTripleScalarIso₂₃ F a
  let c₁₃ := actualStableCechTripleScalarIso₁₃ F a
  have hGeom : c₂₃.inv.trans c₁₂.inv = c₁₃.inv :=
    congrArg CategoryTheory.Iso.inv (actualStableCechTripleScalarIso_comp F a h)
  have h₀ := actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback_comp
    (R := T₁) (F := F₁ (R := R) F) (H := F₂ (R := R) F) (J := F₃ (R := R) F)
    c₁₂.inv c₂₃.inv
  exact h₀.trans (congrArg (fun c => actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback
    (R := T₁) (F := F₁ (R := R) F) (H := F₃ (R := R) F) c) hGeom)

/-- The original triple section-ring cocycle in the orientation of the
actual normalized affine descent datum. -/
theorem actualStableLogarithmicTripleForwardComparison_comp
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    (actualStableLogarithmicTripleForwardComparison₂₃ F a).comp
      (actualStableLogarithmicTripleForwardComparison₁₂ F a) =
      actualStableLogarithmicTripleForwardComparison₁₃ F a :=
  compositeThroughRingEquiv (b₃ (R := R) F).toRingEquiv (b₂ (R := R) F).toRingEquiv
    (b₁ (R := R) F).toRingEquiv (s₂₃ (R := R) F a) (s₁₂ (R := R) F a)
    (s₁₃ (R := R) F a) (tripleFamilySectionAlgebra_forward_comp F a h)

end WP.AlgebraicGeometry.MarkedCurves
