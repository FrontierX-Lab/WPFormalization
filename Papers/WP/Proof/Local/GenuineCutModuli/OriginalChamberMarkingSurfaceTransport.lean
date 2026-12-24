import Papers.WP.Proof.Local.CoreMarking.Marking

/-! Move the fixed original marking between the two provably equal
presentations of the actual complete child surface. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option linter.dupNamespace false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CoreMarking

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation

variable {R : CofiniteSurfaceGroup} {G H : SurfaceGroup} {n k : ℕ}
  {P : PeripheralSystem R.val (n+k)} {Q : PeripheralSystem G n} {B : BoundarySystem G k}

/-- The equality of complete child surfaces preserves the literal deck matrices. -/
def equalSurfaceDeck (e : G = H) : Deck G ≃* Deck H := by
  subst H
  exact MulEquiv.refl _

@[simp] theorem equalSurfaceDeck_coe (e : G = H) (d : Deck G) :
    (equalSurfaceDeck e d : PSL2) = (d : PSL2) := by subst H; rfl

/-- The original marking in the equal complete child presentation. -/
def CoreMarking.equalSurface (M : CoreMarking R G P Q B) (e : G = H) :
    CoreMarking R H P (e ▸ Q) (e ▸ B) := by
  subst H
  exact M

@[simp] theorem CoreMarking.equalSurface_equivalence (M : CoreMarking R G P Q B) (e : G = H) :
    (M.equalSurface e).equivalence = M.equivalence.trans (equalSurfaceDeck e) := by subst H; rfl

/-- Transporting there and back also identifies the original boundary and cusp systems. -/
theorem exists_equalSurface_original_marking (e : G = H) (M : CoreMarking R H P (e ▸ Q) (e ▸ B)) :
    ∃ N : CoreMarking R G P Q B, N.equalSurface e = M := by
  subst H
  exact ⟨M,rfl⟩

end WP.V5.Local.CoreMarking
