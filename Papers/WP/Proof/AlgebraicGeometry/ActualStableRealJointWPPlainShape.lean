import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainTransfer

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

variable {C D Z : Physical.Object g n} {m k : ℕ}
attribute [local instance] PlainPiece.smooth
namespace PlainSplit
variable (R : PlainSplit Z k) (A : PlainSplit C m) (B : PlainSplit D m)

abbrev Shape (k m : ℕ) := (Fin (k + 1) → Fin (m + 1)) × (Fin (m + 1) → ℕ × ℕ)

def shape (e : Plain Z → Plain C) : Shape k m :=
  (R.imageIndex A e,fun j => ((A.piece j).genus,(A.piece j).marks))

theorem same_shape {e : Plain Z ≃ Plain C} (he : MapsPlots e) (he' : MapsPlots e.symm)
    {f : Plain Z ≃ Plain D} (hf : MapsPlots f) (hf' : MapsPlots f.symm)
    (h : R.shape A e = R.shape B f) (hb : B.Presents D B.original) :
    ∃ a, A.Presents D a := by
  let u := e.symm.trans f
  have hu : MapsPlots u :=
    fun a z ha => hf (e.symm ∘ a) z (he' a z ha)
  have hv : MapsPlots u.symm :=
    fun a z ha => he (f.symm ∘ a) z (hf' a z ha)
  have hi (j) : A.imageIndex B u j = j := by
    let x := (A.piece j).project (Classical.choice (A.piece j).core_nonempty)
    have hx : A.index x = j := A.label _ _
    have ht : A.index (e (e.symm x)) = B.index (f (e.symm x)) := by
      rw [← R.image_eq A e he,← R.image_eq B f hf]
      exact congrFun (congrArg Prod.fst h) _
    rw [e.apply_symm_apply,hx] at ht
    exact (A.index_project B u hu j _).symm.trans ht.symm
  have hs (j) := congrFun (congrArg Prod.snd h) j
  choose a ha ha' using fun j => A.match_one B u hu hv j (hi j)
    (congrArg Prod.fst (hs j)) (congrArg Prod.snd (hs j))
  exact A.transfer B hb a ha ha'

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
