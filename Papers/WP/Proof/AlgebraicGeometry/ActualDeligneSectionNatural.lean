import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionSquare

/-! The pullback square on the whole graded rings, before and after choosing affine grounds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

def Square {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (a : A →+* B) (b : A →+* C) (c : B →+* D) (u : C →+* D) :=
  ∀ x, u (b x) = c (a x)

private theorem square_of_comp {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (a : A →+* B) (b : A →+* C) (c : B →+* D) (u : C →+* D)
    (h : u.comp b = c.comp a) : Square a b c u :=
  fun x => RingHom.congr_fun h x

open Opposite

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

abbrev inFrames (T₀ : μ → Y.Opens) (H₀ : Frames N T₀) (hT₀ : iSup T₀ = ⊤) :
    actualZariskiLineSectionRing O (change O F) →+*
      actualZariskiLineSectionRing T₀ (change T₀ H₀) :=
  actualRankOneSectionRing_pullbackToFrames O F f b hO T₀ H₀ hT₀

private theorem inFrames_apply (T₀ : μ → Y.Opens) (H₀ : Frames N T₀) (hT₀ : iSup T₀ = ⊤)
    (z : actualZariskiLineSectionRing O (change O F)) :
    inFrames O F f b hO T₀ H₀ hT₀ z =
      actualRankOneSectionRing_pullbackToFrames O F f b hO T₀ H₀ hT₀ z := rfl

local notation "P₁" => inFrames O F f b hO T H hT
local notation "P₂" => inFrames P G f c hP Q J hQ
local notation "A" => Graded.hom (gradedMap O F P G a hO hP)
local notation "B" => Graded.hom (gradedMap T H Q J u hT hQ)

include e in
private theorem typed_square (d : ℕ) (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    B (P₁ x) = P₂ (A x) := by
  rw [inFrames_apply, inFrames_apply]
  exact square_grade O F P G f b c T H Q J hO hP hT hQ a u e d x hx

private theorem of_graded {r : ∀ i j, Γ(X, O i ⊓ O j)} {r' : ∀ i j, Γ(X, P i ⊓ P j)}
    {s : ∀ i j, Γ(Y, T i ⊓ T j)} {s' : ∀ i j, Γ(Y, Q i ⊓ Q j)}
    (w : Graded O P r r') (n : Graded T Q s s')
    (m : actualZariskiLineSectionRing O r →+* actualZariskiLineSectionRing T s)
    (l : actualZariskiLineSectionRing P r' →+* actualZariskiLineSectionRing Q s')
    (h : ∀ d x, x ∈ actualZariskiLineSectionRing_grade O r d →
      n.hom (m x) = l (w.hom x)) :
    Square w.hom.toRingHom m l n.hom.toRingHom := by
  refine square_of_comp _ _ _ _ ?_
  apply DirectSum.ringHom_ext
  intro d x
  exact h d _ ⟨x,rfl⟩

include e in
theorem square :
    Square (A).toRingHom P₁ P₂ (B).toRingHom := by
  refine of_graded (r := change O F) (r' := change P G) (s := change T H) (s' := change Q J)
    O P T Q (gradedMap O F P G a hO hP) (gradedMap T H Q J u hT hQ) P₁ P₂ ?_
  intro d x hx
  exact typed_square O F P G f b c T H Q J hO hP hT hQ a u e d x hx

variable {R D : Type} [CommRing R] [CommRing D]
    (p : X ⟶ Spec (CommRingCat.of R)) (q : Y ⟶ Spec (CommRingCat.of D))

include e in
theorem ground_square :
    Square (groundMap O F P G a hO hP p).toRingHom
      (actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT)
      (actualRankOneSectionRing_groundPullbackToFrames P G Q J p q f c hP hQ)
      (groundMap T H Q J u hT hQ q).toRingHom :=
  square O F P G f b c T H Q J hO hP hT hQ a u e

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
