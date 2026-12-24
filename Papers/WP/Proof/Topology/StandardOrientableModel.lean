import Papers.WP.Proof.Topology.TrueSphereSingularEuler
import Mathlib.Topology.Homeomorph.Lemmas

/-! Literal standard orientable polygonal models, including the genuine sphere at (0,0). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.StandardOrientable

open LeanEval.Topology.ClassificationOfSurfaces
open CanonicalOrientableBoundary

/-- The original singular homology expression, with integer subtraction. -/
def singularEuler (X : Type) [TopologicalSpace X] : ℤ :=
  (Module.finrank ℚ (RationalHomology.group X 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group X 1) +
    Module.finrank ℚ (RationalHomology.group X 2)

/-- The genuine Euclidean sphere at (0,0), and the literal commutator-pairing quotient otherwise. -/
def model (p b : ℕ) : TopCat.{0} :=
  if p = 0 ∧ b = 0 then TopCat.of SphereRepresentative else TopCat.of (Quot (OrientableRel p b))

/-- The sphere has empty boundary; other models have precisely their original free-side subset. -/
def boundary : (p b : ℕ) → Set (model p b)
  | 0, 0 => ∅
  | 0, b + 1 => freeSideSet 0 (b + 1)
  | p + 1, b => freeSideSet (p + 1) b

@[simp]
theorem model_zero : model 0 0 = TopCat.of SphereRepresentative := by
  simp [model]

/-- The exceptional standard model is literally the genuine sphere. -/
def sphereModelHomeomorph : model 0 0 ≃ₜ SphereRepresentative := Homeomorph.refl _

/-- For admissible indices the standard model is literally the original polygon quotient. -/
def orientableModelHomeomorph (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    model p b ≃ₜ Quot (OrientableRel p b) := by
  cases p with
  | zero =>
      cases b with
      | zero => omega
      | succ b => exact Homeomorph.refl _
  | succ p => exact Homeomorph.refl _

/-- The identity bridge preserves precisely the original standard free-side subset. -/
theorem orientableModel_boundary (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (x : model p b) :
    x ∈ boundary p b ↔ orientableModelHomeomorph p b hvalid x ∈ freeSideSet p b := by
  cases p with
  | zero =>
      cases b with
      | zero => omega
      | succ b => rfl
  | succ p => rfl

/-- This includes both the closed sphere and all admissible original orientable models. -/
theorem model_singular_euler (p b : ℕ) :
    singularEuler (model p b) = (2 : ℤ) - 2 * (p : ℤ) - (b : ℤ) := by
  cases p with
  | zero =>
      cases b with
      | zero => simpa [singularEuler, model] using TrueSphereEuler.sphere_singular_euler
      | succ b =>
          exact CanonicalOrientableEuler.orientable_singular_euler 0 (b + 1) (by omega)
  | succ p =>
      exact CanonicalOrientableEuler.orientable_singular_euler (p + 1) b (by omega)

/-- Finiteness concerns genuine singular homology of this very same model. -/
theorem model_homology_finite (p b n : ℕ) :
    Module.Finite ℚ (RationalHomology.group (model p b) n) := by
  cases p with
  | zero =>
      cases b with
      | zero => exact TrueSphereEuler.sphere_homology_finite n
      | succ b => exact CanonicalOrientableEuler.model_homology_finite 0 (b + 1) (by omega) n
  | succ p => exact CanonicalOrientableEuler.model_homology_finite (p + 1) b (by omega) n

/-- The boundary subset has exactly b connected components, including the empty sphere boundary. -/
theorem boundary_components_card (p b : ℕ) :
    Nat.card (ConnectedComponents (boundary p b)) = b := by
  cases p with
  | zero =>
      cases b with
      | zero =>
          have : IsEmpty (ConnectedComponents (∅ : Set SphereRepresentative)) :=
            ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
          simpa only [boundary] using
            (Nat.card_of_isEmpty (α := ConnectedComponents (∅ : Set SphereRepresentative)))
      | succ b => exact freeSideComponents_card 0 (b + 1) (by omega)
  | succ p => exact freeSideComponents_card (p + 1) b (by omega)

/-- An actual homeomorphism induces an equivalence of actual connected components. -/
def componentsEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv := by
    intro x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    simp
  right_inv := by
    intro y
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    simp

/-- Homeomorphism invariance of the same integer singular Euler expression. -/
theorem singularEuler_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : singularEuler X = singularEuler Y := by
  have h0 := RationalHomology.finrank_eq_of_homotopyEquiv e.toHomotopyEquiv 0
  have h1 := RationalHomology.finrank_eq_of_homotopyEquiv e.toHomotopyEquiv 1
  have h2 := RationalHomology.finrank_eq_of_homotopyEquiv e.toHomotopyEquiv 2
  unfold singularEuler
  rw [h0, h1, h2]

end WP.Topology.StandardOrientable
