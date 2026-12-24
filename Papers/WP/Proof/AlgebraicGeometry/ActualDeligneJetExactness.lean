import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGradedPrincipalPart

/-! Exactness on the original affine-ground power pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

def Recovers {R A B W : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [AddCommGroup W] [Module R W] (U : Submodule R A) (V : Submodule R B)
    (i : A →ₐ[R] B) (l : B →ₗ[R] W) :=
  ∀ y : B, y ∈ V → l y = 0 → ∃ x ∈ U, i x = y

def CoversJets {R B W : Type} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup W] [Module R W] (V : Submodule R B) (l : B →ₗ[R] W) :=
  ∀ w, ∃ y ∈ V, l y = w

open TopologicalSpace WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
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
    {U : X.Opens} {i : ι} {j : κ} (hi : U ≤ O i) (hj : U ≤ P j) (t : Γ(X,U))
    (ht : ∃ w : Γ(X,U), IsUnit w ∧
      openCoefficientRestriction (le_inf hi hj)
        (value (joint O P) (jointLeft O F P) (jointRight O P G) a (i,j)) = w * t)
    {T : Scheme.{0}} (s : T ⟶ X) [IsClosedImmersion s]
    (hs : s ⁻¹ᵁ U = ⊤)
    (ho : ∀ (V : X.Opens), Disjoint (Set.range V.ι) (Set.range s) →
      IsIso ((Scheme.Modules.pullback V.ι).map a))
    (d : ℕ)

include ht hs ho in
theorem recovers :
    letI := (affineGroundConstants p U).hom.toAlgebra
    Recovers (actualAffineSectionRing_grade p O (change O F) d)
      (actualAffineSectionRing_grade p P (change P G) d) (groundMap O F P G a hO hP p)
      (jet P G p hj t d) := by
  intro y hy he
  change Ideal.Quotient.mk (Ideal.span {t ^ d}) (coord P G hj y) = 0 at he
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at he
  exact graded_recover O F P G a hO hP p hi hj t ht s hs ho d y hy he

include hO hP ht hs ho in
theorem coversJets
    (hz : Subsingleton (actualNativeAffineModuleCohomology p (powers O F d) 1)) :
    letI := (affineGroundConstants p U).hom.toAlgebra
    CoversJets (actualAffineSectionRing_grade p P (change P G) d) (jet P G p hj t d) := by
  intro w
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨y,hy,he⟩ := graded_lift O F P G a hO hP p hi hj t ht s hs ho d hz q
  exact ⟨y,hy,Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr he)⟩

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
