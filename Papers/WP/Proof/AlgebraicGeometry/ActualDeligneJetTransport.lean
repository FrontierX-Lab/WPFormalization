import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLineSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionChartEvaluation

/-! Actual Cartier parameter comparison and transported truncated jets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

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

private theorem solve {A : Type} [CommRing A] (a b : Aˣ) (t s : A)
    (he : b.val * s = a.val * t) : ∃ u : Aˣ, t = s * u := by
  refine ⟨b * a⁻¹, ?_⟩
  rw [Units.val_mul, ← mul_assoc, mul_comm s, he, mul_comm (a : A), mul_assoc,
    Units.mul_inv, mul_one]

include e hO hP in
theorem parameters {t : Γ(X,U)} {v : Γ(Y,V)}
    (ha : ∃ w : Γ(X,U), IsUnit w ∧ entry O F P G a hi hj = w * t)
    (hu : ∃ w : Γ(Y,V), IsUnit w ∧ entry T H Q J u hr hs = w * v) :
    ∃ w : Γ(Y,V)ˣ, f.appLE U V k t = v * w := by
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := ha
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hu
  let m := multiplier O F f b hO T H hi k hr
  let n := multiplier P G f c hP Q J hj k hs
  refine solve (n * Units.map (f.appLE U V k).hom.toMonoidHom w) (z * m) _ _ ?_
  have he := entry_square O F P G f b c T H Q J hO hP a u e hi hj k hr hs
  rw [hz,hw,map_mul,mul_assoc,mul_comm v,← mul_assoc,← mul_assoc] at he
  exact he

theorem reduced_value {R D : Type} [CommRing R] [CommRing D]
    (p : X ⟶ Spec (CommRingCat.of R)) (q : Y ⟶ Spec (CommRingCat.of D))
    (t : Γ(X,U)) (v : Γ(Y,V)) (w : Γ(Y,V)ˣ) (hw : f.appLE U V k t = v * w)
    (d l : ℕ) (x : actualAffineSectionRing p O (change O F))
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d)
    (he : jet O F p hi t d x = Ideal.Quotient.mk _ (t ^ l)) :
    jet T H q hr v d
        (actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT x) =
      Ideal.Quotient.mk _ ((multiplier O F f b hO T H hi k hr : Γ(Y,V)) ^ d *
        (v * w) ^ l) := by
  change Ideal.Quotient.mk (Ideal.span {t ^ d}) (coord O F hi x) = _ at he
  have h₁ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have h₂ := map_dvd (f.appLE U V k).hom h₁
  change (f.appLE U V k).hom t = _ at hw
  rw [map_pow, map_sub, map_pow, hw, mul_pow] at h₂
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  change v ^ d ∣ coord T H hr
    (actualRankOneSectionRing_pullbackToFrames O F f b hO T H hT x) - _
  rw [pulled_value O F f b hO T H hT hi k hr d x hx, ← mul_sub]
  exact dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans h₂) _

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
