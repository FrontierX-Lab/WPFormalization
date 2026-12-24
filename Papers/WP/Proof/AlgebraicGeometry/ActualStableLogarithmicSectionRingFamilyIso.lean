import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFiniteFrames

/-! Isomorphisms of original stable marked families induce graded algebra
isomorphisms between their actual finite-frame logarithmic section rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

section RankOne

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
  {ι κ : Type} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (P : κ → Y.Opens)
  (G : ∀ i, N.over (P i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (P i)))
  (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of R))
  (f : Y ⟶ X) [IsIso f] (b : (Scheme.Modules.pullback f).obj M ≅ N)
  (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private abbrev coeff {Z : Scheme.{0}} {J : Type} {L : Z.Modules} (A : J → Z.Opens)
    (B : ∀ i, L.over (A i) ≅ SheafOfModules.unit (Z.ringCatSheaf.over (A i)))
    (i j : J) : Γ(Z, A i ⊓ A j) := actualOpenFrameTransition A B i j

local notation "Source" => actualAffineSectionRing q O (coeff O F)
local notation "Target" => actualAffineSectionRing p P (coeff P G)

/-- The genuine comparison along a total-scheme isomorphism over an affine
base is an algebra isomorphism over that original base. -/
def actualRankOneSectionRing_groundIsoOfTotalIso (hf : f ≫ q = p) : Source ≃ₐ[R] Target where
  __ := actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP
  commutes' r := by
    change actualRankOneSectionRing_isoOfTotalIso O F P G f b hO hP
        (actualZariskiLineSectionRing_structureMap O (coeff O F) (affineGroundConstantsTop q r)) =
      actualZariskiLineSectionRing_structureMap P (coeff P G) (affineGroundConstantsTop p r)
    rw [actualRankOneSectionRing_isoOfTotalIso_structureMap]
    have h : affineGroundConstantsTop q ≫ f.appTop = affineGroundConstantsTop p := by
      unfold affineGroundConstantsTop
      rw [Category.assoc, ← Scheme.Hom.comp_appTop, hf]
    exact congrArg (actualZariskiLineSectionRing_structureMap P (coeff P G))
      (ConcreteCategory.congr_hom h r)

/-- The comparison over the original affine base preserves and detects
every homogeneous degree in the ground-linear grading. -/
theorem actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade (hf : f ≫ q = p)
    (d : ℕ) (s : Source) :
    actualRankOneSectionRing_groundIsoOfTotalIso O F P G q p f b hO hP hf s ∈
        actualAffineSectionRing_grade p P (coeff P G) d ↔
      s ∈ actualAffineSectionRing_grade q O (coeff O F) d :=
  actualRankOneSectionRing_isoOfTotalIso_mem_grade O F P G f b hO hP d s

end RankOne

section Stable

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev U (i : Fin (C F).size) := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(F.prestable.curve, U F i ⊓ U F j) :=
  actualOpenFrameTransition (U F) (C F).frame i j

/-- The actual logarithmic section algebra, graded by the original powers and
using the genuine finite affine frames. -/
abbrev actualStableLogarithmicFiniteFrameSectionAlgebra : Type :=
  actualAffineSectionRing F.prestable.projection (U F) (u F)

/-- Each degree is exactly the original power sections over the original base. -/
abbrev actualStableLogarithmicFiniteFrameSectionAlgebra_grade (d : ℕ) :
    Submodule R (actualStableLogarithmicFiniteFrameSectionAlgebra F) :=
  actualAffineSectionRing_grade F.prestable.projection (U F) (u F) d

variable {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)

/-- An exact isomorphism of the original stable curves with the ordered marks
compares their true logarithmic section algebras over the affine base. -/
def actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso :
    actualStableLogarithmicFiniteFrameSectionAlgebra F ≃ₐ[R]
      actualStableLogarithmicFiniteFrameSectionAlgebra H :=
  actualRankOneSectionRing_groundIsoOfTotalIso (U F) (C F).frame (U H) (C H).frame
    F.prestable.projection H.prestable.projection a.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso a) (C F).covers (C H).covers a.hom_over

/-- The original marked-family isomorphism transports each original
homogeneous logarithmic power to the identical degree. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso_mem_grade
    (d : ℕ) (s : actualStableLogarithmicFiniteFrameSectionAlgebra F) :
    actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso a s ∈
        actualStableLogarithmicFiniteFrameSectionAlgebra_grade H d ↔
      s ∈ actualStableLogarithmicFiniteFrameSectionAlgebra_grade F d := by
  unfold actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso
  apply actualRankOneSectionRing_groundIsoOfTotalIso_mem_grade

end Stable

end WP.AlgebraicGeometry.MarkedCurves
