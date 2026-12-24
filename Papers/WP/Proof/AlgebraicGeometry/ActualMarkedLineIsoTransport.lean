import Papers.WP.Proof.AlgebraicGeometry.ActualFunctionalUnitSection
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineFromTwoSections

/-! Transport the original Cartier section and the genuine ratio through
a marked scheme isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

set_option maxHeartbeats 1200000 in
-- The genuine inclusion in the structure module is preserved by the marked isomorphism.
/-- The canonical section of the original marked Cartier line is
preserved under the same marked scheme isomorphism over the affine ground. -/
theorem actualSingleMarkDivisorSection_pullback_of_markedIso {R : Type} [CommRing R]
    {g n : ℕ} (A B : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (f : A.prestable.curve ≅ B.prestable.curve)
    (hOver : f.hom ≫ B.prestable.projection = A.prestable.projection) (i : Fin n)
    (h : A.prestable.marks i ≫ f.hom = B.prestable.marks i) :
    pull f.hom (actualSingleMarkDivisorSection B i) ≫
      (actualSingleMarkDivisorLine_pullbackIso_of_markedIso A B f i h).hom =
        actualSingleMarkDivisorSection A i := by
  let e := actualSectionIdeal_pullbackIso_of_iso (A.prestable.marks i) (B.prestable.marks i) f h
  let j := inclusion (B.prestable.marks i)
  have hComp : f.hom ≫ B.prestable.projection =
      A.prestable.projection ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    have hid : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := rfl
    rw [hid, Spec.map_id, Category.comp_id]
    exact hOver
  have hInc : e.hom ≫ inclusion (A.prestable.marks i) = pullUnitFunctional f.hom j :=
    actualSectionIdeal_pullbackIso_of_iso_inclusion _ _ f h
  have hFunc : e.inv ≫ pullUnitFunctional f.hom j = inclusion (A.prestable.marks i) := by
    rw [← hInc, Iso.inv_hom_id_assoc]
  calc
    _ = actualFunctionalUnitSection (e.inv ≫ pullUnitFunctional f.hom j) :=
      actualFunctionalUnitSection_pullback_transport B.prestable.projection A.prestable.projection
        f.hom hComp j e
    _ = _ := congrArg actualFunctionalUnitSection hFunc

private theorem pull_transport_assoc {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {M : X.Modules} {N : Y.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t : unit X ⟶ M) (u : unit Y ⟶ N) (h : pull f t ≫ e.hom = u) :
    pull g u = pull (g ≫ f) t ≫
      (Scheme.Modules.pullbackComp g f).inv.app M ≫ (Scheme.Modules.pullback g).map e.hom := by
  let P := Scheme.Modules.pullback g
  let E := unitPullbackIso g
  let a := Scheme.Modules.pullbackComp g f
  have hc : pull g (pull f t) ≫ a.hom.app M = pull (g ≫ f) t :=
    actualUnitSourceSection_pullbackComp g f t
  calc
    _ = pull g (pull f t) ≫ P.map e.hom := by
      change E.inv ≫ P.map u = (E.inv ≫ P.map (pull f t)) ≫ P.map e.hom
      rw [← h, P.map_comp, Category.assoc]
    _ = (pull g (pull f t) ≫ a.hom.app M) ≫ a.inv.app M ≫ P.map e.hom := by
      rw [Category.assoc, a.hom_inv_id_app_assoc]
    _ = _ := by rw [hc]

set_option maxHeartbeats 1200000 in
-- The same canonical pullback composition iso transports the original frame.
/-- The generator property is unchanged under exact line transport and
composition with the original scheme morphism. -/
theorem actualMarkedLinePullSection_isIso_of_transport_iff {X Y Z : Scheme.{0}}
    (f : Y ⟶ X) (g : Z ⟶ Y) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t : unit X ⟶ M) (u : unit Y ⟶ N) (h : pull f t ≫ e.hom = u) :
    IsIso (pull g u) ↔ IsIso (pull (g ≫ f) t) := by
  let c := (Scheme.Modules.pullbackComp g f).inv.app M ≫ (Scheme.Modules.pullback g).map e.hom
  have hU : pull g u = pull (g ≫ f) t ≫ c := pull_transport_assoc f g e t u h
  rw [hU]
  constructor
  · intro _
    exact IsIso.of_isIso_comp_right _ c
  · intro _
    infer_instance

set_option maxHeartbeats 1250000 in
-- Both sections use the same exact pulled line comparison.
/-- The genuine ratio of the two transported sections equals the ratio
of the original sections along the original composite. -/
theorem actualMarkedLinePullSection_ratio_eq_of_transport {X Y Z : Scheme.{0}}
    (f : Y ⟶ X) (g : Z ⟶ Y) {M : X.Modules} {N : Y.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (t₀ t₁ : unit X ⟶ M) (u₀ u₁ : unit Y ⟶ N)
    (h₀ : pull f t₀ ≫ e.hom = u₀) (h₁ : pull f t₁ ≫ e.hom = u₁)
    [IsIso (pull g u₀)] [IsIso (pull (g ≫ f) t₀)] :
    unitCoefficient (pull g u₁ ≫ inv (pull g u₀)) =
      unitCoefficient (pull (g ≫ f) t₁ ≫ inv (pull (g ≫ f) t₀)) := by
  apply congrArg unitCoefficient
  apply (cancel_mono (pull g u₀)).mp
  calc
    _ = pull g u₁ := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = _ := by
      rw [pull_transport_assoc f g e t₁ u₁ h₁, pull_transport_assoc f g e t₀ u₀ h₀,
        Category.assoc, IsIso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
