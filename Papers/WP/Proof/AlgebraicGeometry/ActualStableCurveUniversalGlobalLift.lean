import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIsoMapSpreading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalOpenChart

/-! Over a fixed unmarked stable family of genus at least two the
marked fibre is equivalent to the category of tests of the total curve.
The proof uses stalks, not just geometric points, for the expansion step. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) [Y.base.IsSeparated]
    (X : markedOverCurve h Y)

private abbrev S := X.left.base
private abbrev good (V : (S h Y X).Opens) : Prop :=
  actualMarkedIsoWithMap X.left.family (universalExpansionModel h Y X)
    (retainedContraction h Y X) (universalExpansionModelMap h Y X) V.ι

private theorem good_basis (V : (S h Y X).Opens) (x : S h Y X) (hx : x ∈ V) :
    ∃ W : (S h Y X).Opens, good h Y X W ∧ x ∈ W ∧ W ≤ V := by
  let t := (S h Y X).fromSpecStalk x
  have ha := universalExpansionModel_localTest h Y X (R := (S h Y X).presheaf.stalk x) t
  have hr : 2 < 2 * g + 1 := by omega
  obtain ⟨W, hxW, hw⟩ := actualMarkedIsoWithMap_spread X.left.family
    (universalExpansionModel h Y X) (retainedContraction h Y X)
    (universalExpansionModelMap h Y X) X.left.ground hr x ha
  refine ⟨W ⊓ V, hw (W ⊓ V).ι ?_, ⟨hxW, hx⟩, inf_le_right⟩
  rintro _ ⟨z, rfl⟩
  exact z.property.1

private def liftCover : (S h Y X).OpenCover :=
  .mkOfCovers {V : (S h Y X).Opens // good h Y X V} (fun i => i.val.toScheme)
    (fun i => i.val.ι) (fun x => by
      obtain ⟨W, hw, hx, _⟩ := good_basis h Y X ⊤ x (Opens.mem_top x)
      exact ⟨⟨W, hw⟩, ⟨⟨x, hx⟩, rfl⟩⟩)

private instance liftCoverOrder : Preorder (liftCover h Y X).I₀ :=
  inferInstanceAs (Preorder {V : (S h Y X).Opens // good h Y X V})

private instance liftCoverDirected : (liftCover h Y X).LocallyDirected := by
  apply Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
  · intro i j
    change _ ↔ i.val.ι.opensRange ≤ j.val.ι.opensRange
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    rfl
  · apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨W, hw, hxW, hs⟩ := good_basis h Y X V x hx
    exact ⟨W, ⟨⟨W, hw⟩, W.opensRange_ι⟩, hxW, hs⟩

/-- Every original object over the fixed curve admits an actual Cartesian
map to the expansion along the diagonal, even over a nonreduced base. -/
theorem diagonalExpansionImage_all : diagonalExpansionImage h Y X := by
  let B := liftCover h Y X
  let _ (i : B.I₀) : IsLocallyNoetherian (B.X i) :=
    LocallyOfFiniteType.isLocallyNoetherian (B.f i)
  apply diagonalExpansionImage_of_cover h Y X B
  intro i
  exact diagonalExpansionImage_of_testLift h Y X (B.f i) i.property

/-- The full universal-curve equivalence on the locally Noetherian test
category of a stable unmarked family with separated base. -/
theorem universalPointFunctor_isEquivalence :
    (universalPointFunctor h Y).IsEquivalence :=
  (universalPointFunctor_isEquivalence_iff h Y).mpr (diagonalExpansionImage_all h Y)

/-- The equivalence is induced by retaining the image of the original mark. -/
def actualUniversalPointEquivalence :
    markedOverCurve h Y ≌ (universalPointTests Y).FullSubcategory :=
  letI := universalPointFunctor_isEquivalence h Y
  (universalPointFunctor h Y).asEquivalence

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
