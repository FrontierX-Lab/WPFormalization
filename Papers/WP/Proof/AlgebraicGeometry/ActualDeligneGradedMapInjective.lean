import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameMapInjective

/-! Injectivity of the actual homogeneous map after simultaneous refinement. -/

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

def Graded.Embedded {ι κ : Type} {O : ι → X.Opens} {P : κ → X.Opens}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v : ∀ i j, Γ(X, P i ⊓ P j)} (A : Graded O P u v) :=
  Function.Injective A.hom

private theorem trans_injective {ν : Type} {T : ν → X.Opens}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v : ∀ i j, Γ(X, P i ⊓ P j)}
    {w : ∀ i j, Γ(X, T i ⊓ T j)} (A : Graded O P u v) (B : Graded P T v w)
    (hA : A.Embedded) (hB : B.Embedded) :
    (A.trans B).Embedded := fun _ _ he => hA (hB he)

private theorem viaIso_injective (e : M ≅ N) :
    (viaIso O F P G hO hP e).Embedded :=
  (actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP).injective

private theorem viaFrames_injective (H : Frames N O) (hr : Regular O (value O F H a)) :
    (viaFrames O F a H).Embedded := mapInFrames_injective O F H a hr

theorem gradedMap_injective
    (hr : Regular (joint O P) (value (joint O P) (jointLeft O F P) (jointRight O P G) a)) :
    (gradedMap O F P G a hO hP).Embedded := by
  let T := joint O P
  let L := jointLeft O F P
  let J := jointRight O P G
  have hc := joint_cover O P hO hP
  have hA := viaIso_injective O F T L hO hc (Iso.refl M)
  have hB := viaFrames_injective T L a J hr
  have hC := viaIso_injective T J P G hc hP (Iso.refl N)
  exact trans_injective O T _ _ hA (trans_injective T T _ _ hB hC)

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

private theorem scalarMap_injective
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v : ∀ i j, Γ(X, P i ⊓ P j)}
    (A : Graded O P u v) (h : A.Embedded) :
    Function.Injective (scalarMap O P p u v A.hom) := h

theorem groundMap_injective
    (hr : Regular (joint O P) (value (joint O P) (jointLeft O F P) (jointRight O P G) a)) :
    Function.Injective (groundMap O F P G a hO hP p) :=
  scalarMap_injective O P p (gradedMap O F P G a hO hP) (gradedMap_injective O F P G a hO hP hr)

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
