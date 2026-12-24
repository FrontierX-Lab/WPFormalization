import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalEquivalence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyArrowDescent

/-! Only existence of Cartesian lifts on affine tests is needed. Agreement,
naturality and descent are forced by the contraction kernel calculation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) (X : markedOverCurve h Y)

/-- Restrict a comparison with the fixed family along an arbitrary test map. -/
def restrictMarkedOverCurve {T : Scheme.{0}} [IsLocallyNoetherian T] (v : T ⟶ X.left.base) :
    markedOverCurve h Y :=
  CostructuredArrow.mk ((forgetPoint h).map (X.left.pullMap v) ≫ X.hom)

/-- The canonical Cartesian arrow over the test map. -/
def restrictMarkedOverCurveMap {T : Scheme.{0}} [IsLocallyNoetherian T] (v : T ⟶ X.left.base) :
    restrictMarkedOverCurve h Y X v ⟶ X :=
  CostructuredArrow.homMk (X.left.pullMap v) rfl

variable [Y.base.IsSeparated]

private abbrev D := diagonalExpansion h Y

/-- To get a single global lift it suffices to have one lift on each
member of a locally directed open cover, with no gluing hypotheses. -/
theorem diagonalExpansionImage_of_cover (B : X.left.base.OpenCover) [Category B.I₀]
    [B.LocallyDirected] [∀ i, IsLocallyNoetherian (B.X i)]
    (localLift : ∀ i, Nonempty (restrictMarkedOverCurve h Y X (B.f i) ⟶ D h Y)) :
    diagonalExpansionImage h Y X := by
  let Z (i : B.I₀) := restrictMarkedOverCurve h Y X (B.f i)
  let f (i : B.I₀) : Z i ⟶ D h Y := (localLift i).some
  let k (i : B.I₀) := restrictMarkedOverCurveMap h Y X (B.f i)
  let r (i : B.I₀) := X.left.pullMap (B.f i)
  have hb (i : B.I₀) : (f i).left.baseMap = B.f i ≫ retainedTest h Y X :=
    (diagonalExpansion_base h Y (f i)).trans (retainedTest_naturality h Y (k i)).symm
  have agree {i j : B.I₀} (u : (Z i).left ⟶ (Z j).left) (hu : u ≫ r j = r i) :
      u ≫ (f j).left = (f i).left := by
    have he : (forgetPoint h).map u ≫ (Z j).hom = (Z i).hom := by
      change (forgetPoint h).map u ≫ (forgetPoint h).map (r j) ≫ X.hom =
        (forgetPoint h).map (r i) ≫ X.hom
      rw [← Category.assoc, ← (forgetPoint h).map_comp, hu]
    let v : Z i ⟶ Z j := CostructuredArrow.homMk u he
    exact congrArg (fun a : Z i ⟶ D h Y => a.left)
      (diagonalExpansion_unique h Y (v ≫ f j) (f i))
  obtain ⟨a, _, ha⟩ := glue_arrows (Y := (D h Y).left) B (retainedTest h Y X)
    (fun i => (f i).left) hb agree
  have e : (forgetPoint h).map a ≫ (D h Y).hom = X.hom := by
    apply arrow_ext_of_openCover (X := (forgetPoint h).obj X.left)
      B (fun i => (forgetPoint h).obj (Z i).left)
      (fun i => (forgetPoint h).map (r i)) (fun _ => rfl)
      (fun i => (Category.id_comp (B.f i)).symm)
    intro i
    have hia : r i ≫ a = (f i).left := ha i
    rw [← Category.assoc, ← (forgetPoint h).map_comp, hia, CostructuredArrow.w (f i)]
    rfl
  exact ⟨CostructuredArrow.homMk a e⟩

/-- Membership in the full subcategory of diagonal expansions is local
on the actual test scheme. -/
theorem diagonalExpansionImage_iff_affineOpens :
    diagonalExpansionImage h Y X ↔
      ∀ i : X.left.base.affineOpens,
        Nonempty (restrictMarkedOverCurve h Y X (stableAffineOpenBase i) ⟶ D h Y) := by
  constructor
  · rintro ⟨a⟩ i
    exact ⟨restrictMarkedOverCurveMap h Y X (stableAffineOpenBase i) ≫ a⟩
  · intro H
    let _ (i : (affineBasis X.left.base).I₀) :
        IsLocallyNoetherian ((affineBasis X.left.base).X i) :=
      LocallyOfFiniteType.isLocallyNoetherian ((affineBasis X.left.base).f i)
    exact diagonalExpansionImage_of_cover h Y X (affineBasis X.left.base) H

/-- The universal-curve equivalence on the entire marked fibre reduces to
the existence of one geometric lift for each affine base. -/
theorem universalPointFunctor_isEquivalence_iff_affine :
    (universalPointFunctor h Y).IsEquivalence ↔
      ∀ Z : markedOverCurve h Y, IsAffine Z.left.base → Nonempty (Z ⟶ D h Y) := by
  rw [universalPointFunctor_isEquivalence_iff]
  refine ⟨fun H Z _ => H Z, ?_⟩
  intro H Z
  apply (diagonalExpansionImage_iff_affineOpens h Y Z).mpr
  intro i
  exact H _ (inferInstanceAs (IsAffine (Spec Γ(Z.left.base, i.val))))

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
