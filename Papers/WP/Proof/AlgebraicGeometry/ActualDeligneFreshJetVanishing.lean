import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJet

/-! All old logarithmic sections have zero principal part along the added mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

def Kills {R A B W : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [AddCommGroup W] [Module R W] (U : Submodule R A) (i : A →ₐ[R] B) (l : B →ₗ[R] W) :=
  ∀ x : A, x ∈ U → l (i x) = 0

open WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames N P) (a : M ⟶ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

local notation "W" => joint O P
local notation "L" => jointLeft O F P
local notation "J" => jointRight O P G
local notation "hc" => joint_cover O P hO hP

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

theorem kills {i : ι} {j : κ} {V : X.Opens} (hi : V ≤ O i) (hj : V ≤ P j)
    (t : Γ(X,V))
    (ht : ∃ w : Γ(X,V), IsUnit w ∧
      openCoefficientRestriction (le_inf hi hj) (value W L J a (i,j)) = w * t)
    (d : ℕ) :
    letI := (affineGroundConstants p V).hom.toAlgebra
    Kills (actualAffineSectionRing_grade p O (change O F) d) (groundMap O F P G a hO hP p)
      (jet P G p hj t d) := by
  obtain ⟨w, _, hw⟩ := ht
  exact jet_vanish O F P G a hO hP p hi hj t (hw.symm ▸ dvd_mul_left t w) d

end Coefficients

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open WP.AlgebraicGeometry.CurveGenus
open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

namespace Chart

variable {F h} (c : Chart F h)

theorem kills (d : ℕ) :
    letI := c.algebra
    Kills (actualStablePowerPiece (old F h) d) (extend F h) (c.readJet d) :=
  Coefficients.kills (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    O A P B ι (C (old F h)).covers (C F).covers F.prestable.projection
    c.hi c.hj c.t c.factor d

theorem vanishing (d : ℕ) {x : ringOf (old F h)}
    (hx : x ∈ actualStablePowerPiece (old F h) d) :
    c.readJet d (extend F h x) = 0 :=
  c.kills d x hx

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
