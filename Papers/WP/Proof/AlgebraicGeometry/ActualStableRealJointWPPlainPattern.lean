import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainAlgebraic

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable {C D : Physical.Object g n} {m : ℕ}
attribute [local instance] PlainPiece.smooth

namespace PlainSplit
variable (A : PlainSplit C m)

abbrev Labels := (j : Fin (m + 1)) × Fin (A.piece j).marks

abbrev Family (Y : Scheme.{0}) := ∀ j, (A.piece j).model.prestable.curve ⟶ Y

def value {Y : Scheme.{0}} (a : A.Family Y) (l : A.Labels) :=
  (A.piece l.1).model.prestable.marks l.2 ≫ a l.1

def Presents (D : Physical.Object g n) (a : A.Family D.prestable.curve) : Prop :=
  (∀ j, a j ≫ D.prestable.projection = (A.piece j).model.prestable.projection) ∧
  (∀ i, ∃ l, A.value a l = D.prestable.marks i) ∧
  ∀ (Y : Scheme.{0}) (b : A.Family Y),
    (∀ l r, A.value a l = A.value a r → A.value b l = A.value b r) →
    ∃! f : D.prestable.curve ⟶ Y, ∀ j, a j ≫ f = b j

def original : A.Family C.prestable.curve := fun j => (A.piece j).arrow

abbrev Pattern := (A.Labels → A.Labels → Prop) × (A.Labels → Fin n → Prop)

def pattern (D : Physical.Object g n) (a : A.Family D.prestable.curve) : A.Pattern :=
  (fun l r => A.value a l = A.value a r,fun l i => A.value a l = D.prestable.marks i)

theorem epi {a : A.Family D.prestable.curve} (h : A.Presents D a) {Y : Scheme.{0}}
    {u v : D.prestable.curve ⟶ Y} (he : ∀ j, a j ≫ u = a j ≫ v) : u = v := by
  have hd := h.2.2 Y (fun j => a j ≫ v) (by
    intro l r hl
    unfold value at *
    rw [← Category.assoc,← Category.assoc,hl])
  exact hd.unique he (fun _ => rfl)

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
