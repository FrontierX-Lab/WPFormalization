import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainConnected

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

structure PlainPiece (C : Physical.Object g n) where
  genus : ℕ
  marks : ℕ
  stable : 2 < 2 * genus + marks
  model : Physical.Object genus marks
  smooth : Smooth model.prestable.projection
  arrow : model.prestable.curve ⟶ C.prestable.curve
  ground : arrow ≫ C.prestable.projection = model.prestable.projection
  regular : ∀ p : Surface stable model, p ∈ @punctured genus marks stable model smooth →
    (p.point ≫ arrow) (o) ∈ C.prestable.projection.smoothLocus ∧
    ∀ i, p.point ≫ arrow ≠ C.prestable.marks i

variable {C D : Physical.Object g n}

attribute [local instance] PlainPiece.smooth

namespace PlainPiece

variable (P : PlainPiece C)

abbrev Core := punctured P.stable P.model

def project (x : P.Core) : Plain C :=
  ⟨x.val.point ≫ P.arrow,by rw [Category.assoc,P.ground,x.val.ground],
    (P.regular x.val x.property).1,(P.regular x.val x.property).2⟩

theorem core_nonempty : Nonempty P.Core := (plain_connected P.stable P.model).toNonempty

theorem project_plot {a : ℂ → P.Core} {z : ℂ}
    (h : Brody.Plot (fun w => (a w).val.point) z) :
    Brody.Plot (fun w => (P.project (a w)).val) z := h.post P.arrow

end PlainPiece

structure PlainSplit (C : Physical.Object g n) (m : ℕ) where
  piece : Fin (m + 1) → PlainPiece C
  index : Plain C → Fin (m + 1)
  label : ∀ j x, index ((piece j).project x) = j
  cover : ∀ x, ∃ y, (piece (index x)).project y = x
  inj : ∀ j, Function.Injective (piece j).project
  localIndex : ∀ a : ℂ → Plain C, ∀ z, Brody.Plot (fun w => (a w).val) z →
    ∀ᶠ w in 𝓝 z, index (a w) = index (a z)
  lift : ∀ j (a : ℂ → (piece j).Core) z,
    Brody.Plot (fun w => ((piece j).project (a w)).val) z →
    Brody.Plot (fun w => (a w).val.point) z

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
