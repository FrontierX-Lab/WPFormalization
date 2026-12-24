import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismColimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteCoefficientModel

/-! Effective finite coefficient presentation of the genuine groupoid
of stable marked curves. Both objects and their isomorphisms descend. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

variable {g n : ℕ} (R : Type) [CommRing R] [Algebra ℂ R] (s : Finset R)
    (F G : StableMarkedCurveFamily (stageSpec ℂ R s) g n)

/-- The refinement diagram of actual isomorphisms of the two marked families. -/
abbrev actualStableCoefficientHomDiagram : (Over (op s))ᵒᵖ ⥤ Type :=
  (actualTestOverDiagram (stages ℂ R s) (toStage ℂ R s)).op ⋙
    (actualStableMarkedIsomorphismFppfSheaf F G).obj

/-- Its apex consists of actual isomorphisms over the full coefficient ring. -/
abbrev actualStableCoefficientHomCocone : Cocone (actualStableCoefficientHomDiagram R s F G) :=
  (actualStableMarkedIsomorphismFppfSheaf F G).obj.mapCocone
    (actualTestOverCone (stages ℂ R s) (toStage ℂ R s) (stageCone ℂ R s)
      (baseMap ℂ R s) (stageCone_base ℂ R s)).op

/-- The isomorphism set over the given complex algebra is the filtered
colimit over the genuine finite coefficient subalgebras refining the model. -/
def actualStableCoefficientHom_isColimit (hr : 2 < 2 * g + n) :
    IsColimit (actualStableCoefficientHomCocone R s F G) := by
  classical
  let A := affineFiniteCoefficientAlgebra ℂ R s
  exact actualStableMarkedIsomorphism_isColimit (stages ℂ R s) (toStage ℂ R s)
    (stageCone ℂ R s) (baseMap ℂ R s) (stageCone_base ℂ R s) (stageCone_isLimit ℂ R s)
    F G (Spec.algebraMap ℂ A) hr

/-- The actual marked pullback of an isomorphism to the original ring. -/
abbrev actualStableCoefficientHom_map (j : Over (op s))
    (a : cartesianStableFamily F ((toStage ℂ R s).app j) ⟶
      cartesianStableFamily G ((toStage ℂ R s).app j)) :
    cartesianStableFamily F (baseMap ℂ R s) ⟶ cartesianStableFamily G (baseMap ℂ R s) :=
  (actualStableCoefficientHomCocone R s F G).ι.app (op j) a

/-- A specified isomorphism of the scalar extensions is already defined
over one genuine finite coefficient refinement, including its exact value. -/
theorem exists_actualStableCoefficientHom (hr : 2 < 2 * g + n)
    (a : cartesianStableFamily F (baseMap ℂ R s) ⟶ cartesianStableFamily G (baseMap ℂ R s)) :
    ∃ (j : Over (op s)) (b : cartesianStableFamily F ((toStage ℂ R s).app j) ⟶
      cartesianStableFamily G ((toStage ℂ R s).app j)),
      actualStableCoefficientHom_map R s F G j b = a := by
  obtain ⟨j, b, hb⟩ := Types.jointly_surjective_of_isColimit
    (actualStableCoefficientHom_isColimit R s F G hr) a
  exact ⟨j.unop, b, hb⟩

/-- Two actual isomorphisms yield the same isomorphism on the full ring
exactly when they agree on one common finite coefficient refinement. -/
theorem actualStableCoefficientHom_eq_iff (hr : 2 < 2 * g + n) (i j : Over (op s))
    (a : cartesianStableFamily F ((toStage ℂ R s).app i) ⟶
      cartesianStableFamily G ((toStage ℂ R s).app i))
    (b : cartesianStableFamily F ((toStage ℂ R s).app j) ⟶
      cartesianStableFamily G ((toStage ℂ R s).app j)) :
    actualStableCoefficientHom_map R s F G i a = actualStableCoefficientHom_map R s F G j b ↔
    ∃ (k : Over (op s)) (v : k ⟶ i) (w : k ⟶ j),
      (actualStableCoefficientHomDiagram R s F G).map v.op a =
        (actualStableCoefficientHomDiagram R s F G).map w.op b := by
  classical
  have h := Types.FilteredColimit.isColimit_eq_iff (actualStableCoefficientHomDiagram R s F G)
    (actualStableCoefficientHom_isColimit R s F G hr) (i := op i) (j := op j) (xi := a) (xj := b)
  constructor
  · intro he
    obtain ⟨k, v, w, hk⟩ := h.mp he
    exact ⟨k.unop, v.unop, w.unop, hk⟩
  · rintro ⟨k, v, w, hk⟩
    exact h.mpr ⟨op k, v.op, w.op, hk⟩

/-- Finite coefficient presentation of the stable marked groupoid over
complex algebras, with essential surjectivity and the full isomorphism colimit. -/
structure ActualStableFinitePresentation (g n : ℕ) : Prop where
  objects : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n),
    ∃ (s : Finset R) (G : StableMarkedCurveFamily (stageSpec ℂ R s) g n),
      Nonempty (F ⟶ cartesianStableFamily G (baseMap ℂ R s))
  arrows : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (s : Finset R)
    (F G : StableMarkedCurveFamily (stageSpec ℂ R s) g n),
    Nonempty (IsColimit (actualStableCoefficientHomCocone R s F G))

theorem actualStableFinitePresentation (hr : 2 < 2 * g + n)
    (hOpen : ActualGenericStableOpen g n) : ActualStableFinitePresentation g n where
  objects R _ _ A := exists_actualStableFiniteCoefficientModelIso R A hOpen
  arrows R _ _ t A B := ⟨actualStableCoefficientHom_isColimit R t A B hr⟩

end WP.AlgebraicGeometry.MarkedCurves
