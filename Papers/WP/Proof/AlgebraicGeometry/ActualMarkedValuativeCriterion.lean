import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricValuativeCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFinitePresentation

/-! Apply the geometric valuative criterion directly to the original
isomorphism sheaf, without a chosen projective embedding of the test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T D : Scheme.{0}} {g n : ℕ} (F G : StableMarkedCurveFamily S g n)

private abbrev H := (actualStableMarkedIsomorphismFppfSheaf F G).obj

/-- Restriction to an actual test of the base, with the identity arrow on
the original test as the source. -/
def markedIsoRestriction (i : T ⟶ S) :=
  (H F G).map (Over.homMk i (Category.comp_id i) : Over.mk i ⟶ Over.mk (𝟙 S)).op

private theorem pull_surj {C : Type 1} [Category.{0} C]
    {A B : Cᵒᵖ ⥤ Type} (I : A ≅ B) {X Y : C} (j : X ⟶ Y)
    (h : Function.Surjective (B.map j.op)) : Function.Surjective (A.map j.op) := by
  intro x
  obtain ⟨y, hy⟩ := h (I.hom.app (op X) x)
  refine ⟨I.inv.app (op Y) y, ?_⟩
  have he : A.map j.op (I.inv.app (op Y) y) = I.inv.app (op X) (B.map j.op y) :=
    (ConcreteCategory.congr_hom (I.inv.naturality j.op) y).symm
  rw [he, hy]
  exact ConcreteCategory.congr_hom (I.hom_inv_id_app (op X)) x

theorem extend_actualMarkedIso (u : T ⟶ S) (i : D ⟶ T)
    (h : Function.Surjective
      (markedIsoRestriction (cartesianStableFamily F u) (cartesianStableFamily G u) i))
    {P : Over S} (e : (H F G).RepresentableBy P)
    (a : D ⟶ P.left) (ha : a ≫ P.hom = i ≫ u) :
    ∃ b : T ⟶ P.left, i ≫ b = a ∧ b ≫ P.hom = u := by
  let j : Over.mk i ⟶ Over.mk (𝟙 T) := Over.homMk i (Category.comp_id i)
  let L := Over.map u
  let I := actualStableMarkedIsomorphismSheaf_cartesian F G u
  let z : L.obj (Over.mk i) ⟶ P := Over.homMk a ha
  have hs : Function.Surjective ((H F G).map (L.map j).op) :=
    pull_surj I j h
  obtain ⟨w, hw⟩ := hs (e.homEquiv z)
  let k : L.obj (Over.mk (𝟙 T)) ⟶ P := e.homEquiv.symm w
  have he : L.map j ≫ k = z := by
    apply e.homEquiv.injective
    rw [e.homEquiv_comp, show e.homEquiv k = w from e.homEquiv.apply_symm_apply _]
    exact hw
  exact ⟨k.left, congrArg (fun r : L.obj (Over.mk i) ⟶ P => r.left) he,
    (Over.w k).trans (Category.id_comp u)⟩

/-- Generic marked isomorphisms for valuation-ring families with
algebraically closed fraction field extend over the original valuation ring. -/
def stableValuativeExtension (g n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    (_ : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of ℂ))
    (A B : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n),
    Function.Surjective (markedIsoRestriction A B (Spec.algebraMap V K))

/-- Reduction of the finite proper diagonal over an arbitrary complex scheme
to extension on valuation rings with algebraically closed fraction field. -/
theorem exists_actualStableFiniteDiagonal_of_valuativeExtension
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (hr : 2 < 2 * g + n)
    (hv : stableValuativeExtension g n) :
    ∃ Q : Over S, Nonempty ((H F G).RepresentableBy Q) ∧ IsProper Q.hom ∧ IsFinite Q.hom ∧
      FormallyUnramified Q.hom ∧ LocallyOfFinitePresentation Q.hom := by
  obtain ⟨P, ⟨e⟩, ha, hl, hu, hq⟩ :=
    exists_actualStableMarkedRepresentative_finitePresentation F G s hr
  have hp : IsFinite P.hom := by
    apply finite_of_geometricValuationLift
    intro K _ _ V a b h
    exact extend_actualMarkedIso F G b (Spec.algebraMap V K) (hv V (b ≫ s) _ _) e a h
  exact ⟨P, ⟨e⟩, inferInstance, hp, hu, hl⟩

end WP.AlgebraicGeometry.MarkedCurves
