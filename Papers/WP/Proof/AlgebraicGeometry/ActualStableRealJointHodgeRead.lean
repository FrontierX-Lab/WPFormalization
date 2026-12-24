import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRefinement

/-! The linear affine comparison reads the same class on arbitrary refinements. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}} {n m : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (U : Fin n → X.Opens)

abbrev Cocycles := openCoverOneCocycleSubmodule (affineGroundStructureModuleSheaf q) U

abbrev readClass (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤) (s : Cocycles q U) :=
  finiteAffineOpensCechEquivNativeH1 q U a b (Submodule.Quotient.mk s)

private abbrev T (Y : Scheme.{u}) :=
  ShortComplex.mk (Injective.ι (structureAb Y)) (cokernel.π _) (cokernel.condition _)

private theorem exactT (Y : Scheme.{u}) : (T Y).ShortExact :=
  { exact := ShortComplex.exact_cokernel (Injective.ι (structureAb Y)) }

private abbrev E₁ := OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf q) U ≃ₗ[K]
  nativeAffineStructureCohomology q 1

private def Direct (b : iSup U = ⊤) (e : E₁ q U) : Prop :=
  let _ := structureHasExt X
  ∃ l : ∀ j, Function.Surjective ((T X).g.hom.app (op (U j))),
    ∀ s : Cocycles q U, e (Submodule.Quotient.mk s) =
      openCoverCechH1AddEquivNativeH1 (T X) U (exactT X) l b (QuotientAddGroup.mk s)

private theorem direct_cover (R : Fin n → CommRingCat.{u}) (f : ∀ j, Spec (R j) ⟶ X)
    [∀ j, IsOpenImmersion (f j)] (b : (⨆ j, (f j).opensRange) = ⊤) :
    Direct q _ b (finiteAffineCoverCechEquivAffineStructureH1 q R f b) := by
  have h (j : Fin n) : Function.Surjective ((T X).g.hom.app (op (f j).opensRange)) := by
    rw [← Scheme.Hom.image_top_eq_opensRange (f j)]
    exact affineChart_surjective (f j) _ _ _ (exactT X)
  exact ⟨h,fun _ => rfl⟩

private theorem transported {V : Fin n → X.Opens}
    (b : iSup U = ⊤) (d : iSup V = ⊤) (h : U = V) (he : E₁ q U = E₁ q V)
    (e : E₁ q V) (hd : Direct q V d e) :
    Direct q U b (he.mpr e) := by
  subst V
  exact hd

private theorem direct (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤) :
    Direct q U b (finiteAffineOpensCechEquivNativeH1 q U a b) := by
  let f (i : Fin n) : Spec Γ(X, U i) ⟶ X := (a i).isoSpec.inv ≫ (U i).ι
  have h : U = fun j => (f j).opensRange := by
    funext j
    dsimp only [f]
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  have d : (⨆ j, (f j).opensRange) = ⊤ := by rw [← h]; exact b
  exact transported q U b d h (congrArg (E₁ q) h) _
    (direct_cover q (fun j => Γ(X, U j)) f d)

variable (V : Fin m → X.Opens) (r : Fin m → Fin n) (h : ∀ i, V i ≤ U (r i))

def restrictLinear (s : Cocycles q U) : Cocycles q V :=
  restrictCocycle U V r h (structureAb X) s

theorem read_restrict (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤)
    (c : ∀ i, IsAffineOpen (V i)) (d : iSup V = ⊤) (s : Cocycles q U) :
    readClass q V c d (restrictLinear q U V r h s) = readClass q U a b s := by
  let _ := structureHasExt X
  obtain ⟨l,hl⟩ := direct q U a b
  obtain ⟨k,hk⟩ := direct q V c d
  exact (hk _).trans ((read_refinement (T X) U V r h (exactT X) l b k d s).trans (hl s).symm)

end WP.AlgebraicGeometry.MarkedCurves.Hodge
