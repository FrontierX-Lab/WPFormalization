import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshSectionExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGradedMapInjective

/-! The graded algebra injection on true section rings when the retained family is stable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

structure GradedEmbedding {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (U : ℕ → Submodule R A) (V : ℕ → Submodule R B)
    (f : A →ₐ[R] B) : Prop where
  injective : Function.Injective f
  grade (d : ℕ) (x : A) : x ∈ U d → f x ∈ V d

open WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames N P) (a : M ⟶ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

theorem embedding
    (hr : Regular (joint O P) (value (joint O P) (jointLeft O F P) (jointRight O P G) a)) :
    GradedEmbedding (actualAffineSectionRing_grade p O (change O F))
      (actualAffineSectionRing_grade p P (change P G)) (groundMap O F P G a hO hP p) :=
  ⟨groundMap_injective O F P G a hO hP p hr, fun d _ hx => groundMap_grade O F P G a hO hP p d hx⟩

end Coefficients

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open ArbitraryLogarithmic

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

private abbrev opens {m : ℕ} (H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m)
    (i : Fin (C H).size) := ((C H).opens i).val

theorem extend_embedding :
    GradedEmbedding (actualStablePowerPiece (old F h)) (actualStablePowerPiece F) (extend F h) :=
  Coefficients.embedding (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    (opens (old F h)) (C (old F h)).frame (opens F)
    (C F).frame (inclusionLine F h) (C (old F h)).covers (C F).covers
    F.prestable.projection (fun i => value_regular F h _ _ _ (i := i) inf_le_right)

theorem extend_grade (d : ℕ) {x : ringOf (old F h)}
    (hx : x ∈ actualStablePowerPiece (old F h) d) :
    extend F h x ∈ actualStablePowerPiece F d :=
  (extend_embedding F h).grade d x hx

theorem extend_injective : Function.Injective (extend F h) :=
  (extend_embedding F h).injective

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
