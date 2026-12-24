import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameMap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIso

/-! Homogeneous maps over an affine ground for independently chosen actual line frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames N P) (a : M ⟶ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

abbrev joint (i : ι × κ) := O i.1 ⊓ P i.2

def jointLeft : Frames M (joint O P) := fun i => actualOpenFrame_restrict inf_le_left (F i.1)

def jointRight : Frames N (joint O P) := fun i => actualOpenFrame_restrict inf_le_right (G i.2)

include hO hP in
theorem joint_cover : iSup (joint O P) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ iSup O by rw [hO]; trivial)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ iSup P by rw [hP]; trivial)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩

local notation "W" => joint O P
local notation "L" => jointLeft O F P
local notation "J" => jointRight O P G
local notation "hc" => joint_cover O P hO hP

structure Graded {ι κ : Type} (O : ι → X.Opens) (P : κ → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j)) (v : ∀ i j, Γ(X, P i ⊓ P j)) where
  hom : actualZariskiLineSectionRing O u →ₐ[Γ(X, ⊤)] actualZariskiLineSectionRing P v
  grade (d : ℕ) (x : actualZariskiLineSectionRing O u)
    (hx : x ∈ actualZariskiLineSectionRing_grade O u d) :
      hom x ∈ actualZariskiLineSectionRing_grade P v d

def Graded.trans {ι κ ν : Type} {O : ι → X.Opens} {P : κ → X.Opens} {T : ν → X.Opens}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v : ∀ i j, Γ(X, P i ⊓ P j)}
    {w : ∀ i j, Γ(X, T i ⊓ T j)} (A : Graded O P u v) (B : Graded P T v w) :
    Graded O T u w where
  hom := B.hom.comp A.hom
  grade d x hx := B.grade d (A.hom x) (A.grade d x hx)

def viaIso (e : M ≅ N) : Graded O P (change O F) (change P G) where
  hom := (actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP).toAlgHom
  grade d x := (actualRankOneSectionRing_isoOfSheafIso_mem_grade O F P G e hO hP d x).mpr

def viaFrames (H : Frames N O) : Graded O O (change O F) (change O H) where
  hom := mapInFrames O F H a
  grade d _ hx := mapInFrames_grade O F H a d hx

def gradedMap : Graded O P (change O F) (change P G) :=
  (viaIso O F W L hO hc (Iso.refl M)).trans
    ((viaFrames W L a J).trans (viaIso W J P G hc hP (Iso.refl N)))

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

def scalarMap (u : ∀ i j, Γ(X, O i ⊓ O j)) (v : ∀ i j, Γ(X, P i ⊓ P j))
    (b : actualZariskiLineSectionRing O u →ₐ[Γ(X, ⊤)] actualZariskiLineSectionRing P v) :
    actualAffineSectionRing p O u →ₐ[R] actualAffineSectionRing p P v where
  __ := b.toRingHom
  commutes' r := b.commutes (affineGroundConstantsTop p r)

def groundMap : actualAffineSectionRing p O (change O F) →ₐ[R]
    actualAffineSectionRing p P (change P G) :=
  scalarMap O P p (change O F) (change P G) (gradedMap O F P G a hO hP).hom

theorem groundMap_grade (d : ℕ) {x : actualAffineSectionRing p O (change O F)}
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d) :
    groundMap O F P G a hO hP p x ∈ actualAffineSectionRing_grade p P (change P G) d :=
  (gradedMap O F P G a hO hP).grade d x hx

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
