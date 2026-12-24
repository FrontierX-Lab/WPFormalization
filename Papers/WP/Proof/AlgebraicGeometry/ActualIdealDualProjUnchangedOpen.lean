import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjRegularOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Original open charts where the marking expansion leaves the family unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData)
private abbrev c := actualIdealDualRelativeProj_toBase I

/-- The actual affine pullback on an unchanged region is an open chart of
the expansion, and its map to the original curve is also an open immersion. -/
theorem actualIdealDualRelativeProj_unchangedOpenChartAt
    (U : X.affineOpens) (x : actualIdealDualRelativeProj I) (hx : c I x ∈ U.val)
    (hIso : IsIso (pullback.snd (c I) U.property.fromSpec)) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ IsOpenImmersion j ∧ IsOpenImmersion (j ≫ c I) := by
  let a := U.property.fromSpec
  let j := pullback.fst (c I) a
  let k := pullback.snd (c I) a
  let : IsIso k := hIso
  let z := U.property.isoSpec.hom ⟨c I x, hx⟩
  have hz : a z = c I x := by
    change U.property.fromSpec (U.property.isoSpec.hom ⟨c I x, hx⟩) = _
    rw [← Scheme.Hom.comp_apply, U.property.isoSpec_hom_fromSpec]
    rfl
  obtain ⟨q, hq, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c I) (g := a) x z hz.symm
  refine ⟨_, j, q, hq, inferInstance, ?_⟩
  change IsOpenImmersion (pullback.fst (c I) a ≫ c I)
  rw [pullback.condition]
  exact inferInstanceAs (IsOpenImmersion (k ≫ a))

/-- Where the original marking ideal has empty support the same original
open immersion chart exists on the literal projectivization. -/
theorem actualIdealDualRelativeProj_offSupportOpenChartAt
    (x : actualIdealDualRelativeProj I) (h : c I x ∉ (I.support : Set X)) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ IsOpenImmersion j ∧ IsOpenImmersion (j ≫ c I) := by
  let O : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  obtain ⟨V, hV, hx, hSub⟩ := exists_isAffineOpen_mem_and_subset (U := O) h
  let U : X.affineOpens := ⟨V, hV⟩
  have hDisj : Disjoint (I.support : Set X) (U.val : Set X) :=
    Set.disjoint_left.mpr fun _ hLeft hRight => hSub hRight hLeft
  exact actualIdealDualRelativeProj_unchangedOpenChartAt I U x hx
    (actualIdealDualRelativeProj_offSupportChart_isIso I U hDisj)

end WP.AlgebraicGeometry.MarkedCurves
