import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainPieces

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

variable {C D : Physical.Object g n} {m k : ℕ}
attribute [local instance] PlainPiece.smooth

namespace PlainSplit

variable (A : PlainSplit C m) (B : PlainSplit D k)

theorem mapped_index (e : Plain C → Plain D) (he : MapsPlots e) (j : Fin (m + 1))
    (x y : (A.piece j).Core) :
    B.index (e ((A.piece j).project x)) = B.index (e ((A.piece j).project y)) :=
  plain_constant (A.piece j).stable
    (fun u => B.index (e ((A.piece j).project u))) (fun a z ha =>
    B.localIndex (fun w => e ((A.piece j).project (a w))) z
      (he ((A.piece j).project ∘ a) z ((A.piece j).project_plot ha))) x y

def imageIndex (e : Plain C → Plain D) (j : Fin (m + 1)) :=
  B.index (e ((A.piece j).project (Classical.choice (A.piece j).core_nonempty)))

theorem image_eq (e : Plain C → Plain D) (he : MapsPlots e) (x : Plain C) :
    A.imageIndex B e (A.index x) = B.index (e x) := by
  obtain ⟨y,hy⟩ := A.cover x
  exact (A.mapped_index B e he (A.index x) _ y).trans (congrArg (B.index ∘ e) hy)

theorem image_left (e : Plain C ≃ Plain D) (he : MapsPlots e) (hf : MapsPlots e.symm) :
    Function.LeftInverse (B.imageIndex A e.symm) (A.imageIndex B e) := by
  intro j
  let x := Classical.choice (A.piece j).core_nonempty
  have h := A.image_eq B e he ((A.piece j).project x)
  rw [A.label] at h
  rw [h,B.image_eq A e.symm hf,e.symm_apply_apply,A.label]

def imageEquiv (e : Plain C ≃ Plain D) (he : MapsPlots e) (hf : MapsPlots e.symm) :
    Fin (m + 1) ≃ Fin (k + 1) :=
  ⟨_,_,A.image_left B e he hf,B.image_left A e.symm hf he⟩

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
