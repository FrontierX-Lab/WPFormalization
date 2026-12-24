import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenGlobalSectionsBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineResidueLift
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected
import Papers.WP.Proof.Geometry.ModuleHomUnitPullback

/-! The actual global functions and connectedness of arbitrary field fibres
follow on a flat pointed two-open family with projective first cokernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 WP.Geometry.GroundSections
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev O (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev F {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) := (affineGroundModuleSheafFunctor q).obj (O X)

private theorem actualStructureModule_quasicoherent (X : Scheme.{0}) : (O X).IsQuasicoherent := by
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ O X :=
    coproductUniqueIso (fun _ : PUnit ↦ O X)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance

/-- Original ground constants, linear for the actual structure module's
original ground action. -/
def actualGroundStructureTopConstantsLinear {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) : R →ₗ[R] (F q).obj.obj (op ⊤) where
  __ := (constants q).hom.toAddMonoidHom
  map_smul' r s := by
    change constants q (r * s) = r • (show (F q).obj.obj (op ⊤) from constants q s)
    rw [affineGroundModuleSheafFunctor_smul]
    have h : affineGroundConstants q ⊤ = constants q :=
      congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ w) q.appLE_eq_app
    change constants q (r * s) = affineGroundConstants q ⊤ r * constants q s
    rw [h, map_mul]

set_option maxHeartbeats 1500000 in
-- Extend the actual global sections before comparing their original structure constants.
/-- A field fibre of an original flat marked family with projective first
Čech cokernel has only its own constants and is connected. -/
theorem actualFlatMarkedTwoOpenFieldFibre_connected
    {R K : Type} [CommRing R] [Field K] [Algebra R K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of R)} [Flat q] {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
    (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (m : Spec (CommRingCat.of R) ⟶ X) (hm : m ≫ q = 𝟙 _)
    (U : Bool → X.Opens) (hU : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hW : IsAffineOpen (U false ⊓ U true))
    [Module.Projective R ((F q).obj.obj (op (U false ⊓ U true)) ⧸
      (actualTwoOpenDifference (F q) U).range)]
    (hC : Function.Bijective (constants q)) :
    ConnectedSpace Y ∧ Function.Bijective (constants p) := by
  let : (O X).IsQuasicoherent := actualStructureModule_quasicoherent X
  let W (_ : PUnit) : X.Opens := ⊤
  have hCover : iSup W = ⊤ := by simp [W]
  let : Module.Flat R ((F q).obj.obj (op (U false ⊓ U true))) :=
    actualGroundAffineFramedModule_flat q (O X) W (fun _ => Iso.refl _) hCover _ hW
  let e := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso g
  let E := actualGroundPullbackTwoOpenTopSectionsEquiv H (O X) (O Y) e.hom U hU hAff hW
  let eC : R ≃ₗ[R] (F q).obj.obj (op ⊤) :=
    LinearEquiv.ofBijective (actualGroundStructureTopConstantsLinear q) hC
  let eK : K ≃ₗ[K] (F p).obj.obj (op ⊤) :=
    (AlgebraTensorModule.rid R K K).symm ≪≫ₗ
      (AlgebraTensorModule.congr (LinearEquiv.refl K K) eC) ≪≫ₗ E
  let : Module.Finite K ((F p).obj.obj (op ⊤)) := Module.Finite.equiv eK
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let n := H.lift (j ≫ m) (𝟙 _) (by simp [j, Category.assoc, hm])
  have hn : n ≫ p = 𝟙 _ := H.lift_snd _ _ _
  have he : constants p ≫ evaluation n = 𝟙 _ := constants_evaluation p n hn
  have hLeft : Function.LeftInverse (evaluation n) (constants p) := by
    intro x
    change (constants p ≫ evaluation n) x = x
    rw [he]
    rfl
  have hs : Function.Surjective (constants p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eK.finrank_eq
      (f := actualGroundStructureTopConstantsLinear p)).mp hLeft.injective
  let : Nonempty ↥Y := ⟨n (IsLocalRing.closedPoint K)⟩
  exact ⟨actualFieldScheme_connected_of_groundConstants_surjective p hs, ⟨hLeft.injective, hs⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
