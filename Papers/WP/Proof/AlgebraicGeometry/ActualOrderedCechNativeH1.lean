import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPushforward
import Papers.WP.Proof.AlgebraicGeometry.NativeSheafCechH1LinearComparison

/-! The original scalar action on degree-one ordered Čech homology agrees
with native structure-sheaf cohomology over an actual finite affine cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}

set_option maxHeartbeats 850000 in
-- The coefficient linearity is furnished by the native affine-cover comparison.
/-- The original ordered Čech complex computes native first structure
cohomology with its structural scalar action on any finite affine cover. -/
def actualFiniteOrderedCechHomologyOneEquivNativeStructure
    (q : X ⟶ Spec (CommRingCat.of K)) (U : Fin m → X.Opens)
    (hCover : iSup U = ⊤) (hAffine : ∀ i, IsAffineOpen (U i)) :
    (actualFiniteOrderedCechComplex (affineGroundStructureModuleSheaf q) U).homology 1
      ≃ₗ[K] nativeStructureCohomology q 1 := by
  let R (i : Fin m) := Γ(X, U i)
  let f (i : Fin m) : Spec (R i) ⟶ X := (hAffine i).fromSpec
  letI (i : Fin m) : IsOpenImmersion (f i) := inferInstanceAs (IsOpenImmersion (hAffine i).fromSpec)
  have hf : (fun i => (f i).opensRange) = U :=
    funext fun i => (hAffine i).opensRange_fromSpec
  have hTop : (⨆ i, (f i).opensRange) = ⊤ := hf ▸ hCover
  have e := finiteAffineCoverCechLinearEquivStructureH1 q R f hTop
  change OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf q)
    (fun i => (f i).opensRange) ≃ₗ[K] nativeStructureCohomology q 1 at e
  let Comparison (V : Fin m → X.Opens) :=
    OpenCoverLinearCechH1 (affineGroundStructureModuleSheaf q) V ≃ₗ[K]
      nativeStructureCohomology q 1
  have e' : Comparison U := Eq.rec (motive := fun V _ => Comparison V) e hf
  exact actualFiniteOrderedCechHomologyOneEquivOpenCover
    (affineGroundStructureModuleSheaf q) U ≪≫ₗ e'

/-- Čech homology of the actual pushforward of a structure sheaf along
an affine morphism computes native first cohomology of its source. -/
def actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure {Y : Scheme.{0}}
    (f : Y ⟶ X) [IsAffineHom f] (q : X ⟶ Spec (CommRingCat.of K)) (U : Fin m → X.Opens)
    (hCover : iSup U = ⊤) (hAffine : ∀ i, IsAffineOpen (U i)) :
    (actualFiniteOrderedCechComplex ((TopCat.Sheaf.pushforward (ModuleCat K) f.base).obj
      (affineGroundStructureModuleSheaf (f ≫ q))) U).homology 1
        ≃ₗ[K] nativeStructureCohomology (f ≫ q) 1 :=
  ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 1).mapIso
    (actualFiniteOrderedCechComplex_pushforwardIso f (affineGroundStructureModuleSheaf (f ≫ q))
      U)).toLinearEquiv ≪≫ₗ
    actualFiniteOrderedCechHomologyOneEquivNativeStructure (f ≫ q) (fun i => f ⁻¹ᵁ U i)
      (f.iSup_preimage_eq_top hCover) (fun i => (hAffine i).preimage f)

end WP.AlgebraicGeometry.AffineH1
