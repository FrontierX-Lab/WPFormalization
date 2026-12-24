import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeBoundedCechComparisonLift

/-! Genuine global section lifting from finite ordered Čech data, without
requiring the chosen original affine cover to have only two opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
private abbrev k := IsLocalRing.ResidueField R

variable (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of (k (R := R)))) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R)))))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)
    {m : ℕ} (U : Fin m → X.Opens)

private abbrev F := (affineGroundModuleSheafFunctor q).obj M
private abbrev G := (affineGroundModuleSheafFunctor p).obj N
private abbrev V (i : Fin m) := g ⁻¹ᵁ U i
private abbrev C (U : Fin m → X.Opens) := actualFiniteOrderedCechComplex (F q M) U
private abbrev C' := actualFiniteOrderedCechComplex (G p N) (V g U)

/-- The genuine differentials are exact at every positive degree. -/
def actualOrderedCechPositiveExact {K : Type} [CommRing K]
    (C : CochainComplex (ModuleCat.{0} K) ℕ) : Prop :=
  ∀ j : ℕ, Function.Exact
    (fun x : C.X j => (C.d j (j + 1)).hom x)
    (fun x : C.X (j + 1) => (C.d (j + 1) (j + 2)).hom x)

set_option maxHeartbeats 1200000 in
-- Elaborating the two actual Čech terms retains their dependent section modules.
/-- With finite positive cohomology of the original bounded flat Čech complex
and positive exactness after residue scalar extension, the canonical pullback
of actual global sections is surjective. -/
theorem actualGroundPullbackTopSections_surjective_of_orderedCech
    (hU : iSup U = ⊤)
    (hFlat : ∀ j, Module.Flat R ((C q M U).X j))
    (hFinite : ∀ j, Module.Finite R
      ((LinearMap.ker ((C q M U).d (j + 1) (j + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles (C q M U) j)))
    (hExact : actualOrderedCechPositiveExact (C' p g N U))
    (hBij : ∀ j : ℕ, Function.Bijective
      (actualGroundPullbackOrderedCechTensor q p g h M N e U j)) :
    Function.Surjective (actualGroundPullbackSection q p g h M N e ⊤) := by
  let C₀ := C q M U
  let D₀ := C' p g N U
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor q p g h M N e U j
  intro s
  let t := actualFiniteOrderedCech_topCochain (G p N) (V g U) s
  obtain ⟨w,hw⟩ := exists_actualBoundedCechCycleLift_of_comparison C₀ m
    (actualFiniteOrderedCechComplex_bounded (F q M) U) hFlat hFinite
    (fun n => D₀.X n) (fun n x => (D₀.d n (n + 1)).hom x)
    (fun j x => u j x) (fun j => map_zero (u j)) hBij
    (actualGroundPullbackOrderedCechTensor_differential q p g h M N e U)
    hExact t (actualFiniteOrderedCech_topCochain_cycle (G p N) (V g U) s)
  obtain ⟨a,ha⟩ := exists_topSection_of_actualOrderedCechCycle (F q M) U hU w.val w.property
  have hTop : actualFiniteOrderedCech_topCochain (F q M) U a = w.val := funext ha
  have hV : iSup (V g U) = ⊤ := g.iSup_preimage_eq_top hU
  refine ⟨a,actualFiniteOrderedCech_topCochain_injective (G p N) (V g U) hV ?_⟩
  calc
    _ = u 0 ((1 : k (R := R)) ⊗ₜ[R] actualFiniteOrderedCech_topCochain (F q M) U a) :=
      (actualGroundPullbackOrderedCechTensor_topCochain q p g h M N e U a).symm
    _ = u 0 ((1 : k (R := R)) ⊗ₜ[R] w.val) :=
      congrArg (fun x => u 0 ((1 : k (R := R)) ⊗ₜ[R] x)) hTop
    _ = _ := hw

end WP.AlgebraicGeometry.MarkedCurves
