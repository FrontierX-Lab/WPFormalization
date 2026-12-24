import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetTransport

/-! The monomial test expressed as a predicate on the two original affine rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

def Transfers {R S A B C D : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] [CommRing C] [CommRing D] [Algebra R C] [Algebra S D]
    (t : C) (v : D) (u w : Dˣ) (d : ℕ) (V : Submodule R A) (f : A →+* B)
    (x : A →ₗ[R] Jets.Q t d) (y : B →ₗ[S] Jets.Q v d) :=
  ∀ (i : Fin d) (a : A), a ∈ V → x a = Jets.mk (R := R) t d (t ^ i.val) →
    y (f a) = Jets.mk (R := S) v d ((w : D) ^ d * (v * u) ^ i.val)

open Opposite WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X Y : Scheme.{0}} {M M' : X.Modules} {N N' : Y.Modules}
    {ι κ μ ν : Type} (O : ι → X.Opens) (F : Frames M O)
    (P : κ → X.Opens) (G : Frames M' P)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (c : (Scheme.Modules.pullback f).obj M' ≅ N')
    (T : μ → Y.Opens) (H : Frames N T)
    (Q : ν → Y.Opens) (J : Frames N' Q)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hT : iSup T = ⊤) (hQ : iSup Q = ⊤)
    (a : M ⟶ M') (u : N ⟶ N')
    (e : (Scheme.Modules.pullback f).map a ≫ c.hom = b.hom ≫ u)
    {i : ι} {j : κ} {r : μ} {s : ν} {U : X.Opens} {V : Y.Opens}
    (hi : U ≤ O i) (hj : U ≤ P j) (k : V ≤ f ⁻¹ᵁ U) (hr : V ≤ T r) (hs : V ≤ Q s)

theorem transport_columns {R D : Type} [CommRing R] [CommRing D]
    (p : X ⟶ Spec (CommRingCat.of R)) (q : Y ⟶ Spec (CommRingCat.of D))
    (t : Γ(X,U)) (v : Γ(Y,V)) (w : Γ(Y,V)ˣ) (hw : f.appLE U V k t = v * w) (d : ℕ) :
    letI := (affineGroundConstants p U).hom.toAlgebra
    letI := (affineGroundConstants q V).hom.toAlgebra
    Transfers t v w (multiplier O F f b hO T H hi k hr) d
      (actualAffineSectionRing_grade p O (change O F) d)
      (actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT)
      (jet O F p hi t d) (jet T H q hr v d) :=
  fun i : Fin d => reduced_value O F f b T H hO hT hi k hr p q t v w hw d i.val

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
