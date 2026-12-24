import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Limits

/-! A finite reduced scheme over an algebraically closed field is the
disjoint union of its actual rational point schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [Finite ↥X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

include q in
private theorem finiteFieldScheme_discreteTopology : DiscreteTopology ↥X := by
  let : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
  infer_instance

variable [IsAlgClosed K]

/-- The original rational point corresponding to a point of the finite field-scheme. -/
def finiteReducedScheme_rationalPoint (x : X) : Spec (CommRingCat.of K) ⟶ X := by
  let : DiscreteTopology ↥X := finiteFieldScheme_discreteTopology q
  exact pointOfClosedPoint q x (isClosed_discrete _)

@[reassoc (attr := simp)] theorem finiteReducedScheme_rationalPoint_ground (x : X) :
    finiteReducedScheme_rationalPoint q x ≫ q = 𝟙 _ :=
  pointOfClosedPoint_comp _ _ _

@[simp] theorem finiteReducedScheme_rationalPoint_apply (x : X) (v : Spec (CommRingCat.of K)) :
    finiteReducedScheme_rationalPoint q x v = x := pointOfClosedPoint_apply _ _ _ _

private theorem finiteReducedScheme_rationalPoint_open [IsReduced X] (x : X) :
    IsOpenImmersion (finiteReducedScheme_rationalPoint q x) := by
  let : DiscreteTopology ↥X := finiteFieldScheme_discreteTopology q
  let U : X.Opens := ⟨{x}, isOpen_discrete _⟩
  let s := finiteReducedScheme_rationalPoint q x
  have hr : Set.range s ⊆ Set.range U.ι := by
    rintro _ ⟨v, rfl⟩
    rw [finiteReducedScheme_rationalPoint_apply, Scheme.Opens.range_ι]
    exact Set.mem_singleton x
  let a := IsOpenImmersion.lift U.ι s hr
  have ha : a ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id _ _
    (finiteReducedScheme_rationalPoint_ground q x)
  have square : IsPullback (𝟙 _) a s U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans ha.symm⟩
  have : IsClosedImmersion a := MorphismProperty.of_isPullback square inferInstance
  have : Surjective a := ⟨fun v => ⟨IsLocalRing.closedPoint K, Subtype.ext (by
    have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ X => f (IsLocalRing.closedPoint K)) ha
    exact h.trans ((finiteReducedScheme_rationalPoint_apply q x _).trans v.property.symm))⟩⟩
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  change IsOpenImmersion s
  rw [← ha]
  infer_instance

/-- Over an algebraically closed field, the original rational point maps
exhibit every finite reduced scheme as the actual coproduct of those points. -/
theorem finiteReducedScheme_rationalPoints_isColimit [IsReduced X] :
    Nonempty (IsColimit (Cofan.mk X (finiteReducedScheme_rationalPoint q))) := by
  let : ∀ x, IsOpenImmersion (finiteReducedScheme_rationalPoint q x) :=
    finiteReducedScheme_rationalPoint_open q
  have hRange (x : X) : Set.range (finiteReducedScheme_rationalPoint q x) = {x} := by
    rw [Set.range_eq_singleton]
    exact finiteReducedScheme_rationalPoint_apply q x
  apply nonempty_isColimit_cofanMk_of
  · apply eq_top_iff.mpr
    intro x _
    refine Opens.mem_iSup.mpr ⟨x, ?_⟩
    exact ⟨IsLocalRing.closedPoint K, finiteReducedScheme_rationalPoint_apply q x _⟩
  · intro x y hxy
    change Disjoint (finiteReducedScheme_rationalPoint q x).opensRange
      (finiteReducedScheme_rationalPoint q y).opensRange
    rw [disjoint_iff, Opens.ext_iff]
    change Set.range (finiteReducedScheme_rationalPoint q x) ⊓
      Set.range (finiteReducedScheme_rationalPoint q y) = ⊥
    rw [hRange, hRange]
    exact (Set.disjoint_singleton.mpr hxy).eq_bot

end WP.AlgebraicGeometry.MarkedCurves
