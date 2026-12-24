import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedPowerScalarPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationLattice
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationPullFaithful

/-! The old section ring compared to the new ring over the generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained



open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V]
    {K : Type} [CommRing K] [Algebra V K] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g n)
    (G : StableMarkedCurveFamily (pt V) g (n + 1))

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "W" => cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)


variable (k : Fin (n + 1))
    (h : HasFiniteGeometricAutomorphisms
      (Relative.retained
        (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k))
    (e : cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K))) ≅
      kept (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))) k h)

local notation "E" => kept W k h
variable (hr : 2 < 2 * g + n) {d : ℕ} (hd : 2 ≤ d)

private def factor {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (a : R) (x : A) : A := a • x

section Maps
variable {R A B C D : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    (i : A →+* B) (j : B →+* C) (l : C →ₐ[R] D)

private def join : A →+* D := l.toRingHom.comp (j.comp i)

private theorem join_apply (a : A) : join i j l a = l (j (i a)) := rfl

private theorem join_faithful (hj : Function.Injective j) (hl : Function.Injective l)
    {x y : A} (he : join i j l x = join i j l y) : i x = i y := hj (hl he)

private theorem joined_one {H : Type} [CommRing H] (g : H →+* D) :
    l (j (i 1)) = g 1 := by rw [map_one,map_one,map_one,map_one]

private theorem joined_smul {P H : Type} [CommRing P] [CommRing H] [Algebra P R]
    [Algebra P A] [Algebra P H] [Algebra R B] (g : H →+* D)
    (hi : ∀ (a : P) (x : A), i (factor a x) = factor (algebraMap P R a) (i x))
    (hg : ∀ (a : P) (x : H), g (factor a x) = factor (algebraMap P R a) (g x))
    (hj : ∀ (a : R) (x : B), j (factor a x) = factor a (j x)) (a : P) :
    join i j l (a • 1) = g (a • 1) := by
  unfold factor at hi hg hj
  rw [join_apply,hi,hj,map_smul,hg,joined_one i j l g]

end Maps

def oldToGeneric : ringOf F →+* ringOf W :=
  join (pull F t) (forward e) (raiseSection W k h)

theorem old_apply (x : ringOf F) :
    oldToGeneric F G k h e x = raiseSection W k h (forward e (pull F t x)) :=
  join_apply (pull F t) (forward e) (raiseSection W k h) x

private theorem scalars_iff {R A B C : Type} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] (f : A →+* C) (g : B →+* C)
    (h : ∀ a : R, f (a • 1) = g (a • 1)) :
    f.comp (algebraMap R A) = g.comp (algebraMap R B) := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply]
  simpa only [Algebra.smul_def,mul_one] using h a

private theorem pull_smul {m : ℕ} (B : StableMarkedCurveFamily (pt V) g m)
    (a : V) (x : ringOf B) :
    pull B t (factor a x) = factor (algebraMap V K a) (pull B t x) := by
  unfold factor
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, pull_algebraMap B (algebraMap V K) a]

omit [Algebra V K] in
private theorem forward_smul {A B : StableMarkedCurveFamily (pt K) g n}
    (f : A ≅ B) (a : K) (x : ringOf A) :
    forward f (factor a x) = factor a (forward f x) := by
  unfold factor
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, forward_commutes f a]

theorem old_scalars :
    (oldToGeneric F G k h e).comp (algebraMap V (ringOf F)) =
      (pull G t).comp (algebraMap V (ringOf G)) := by
  refine scalars_iff (R := V) (oldToGeneric F G k h e) (pull G t) ?_
  have hl := @joined_smul K (ringOf F) (ringOf U) (ringOf E) (ringOf W)
    _ _ _ _ _ _ _ (pull F t) (forward e) (raiseSection W k h)
    V (ringOf G) _ _ _ _ _ _ (pull G t)
  have h₁ := hl (pull_smul (K := K) F)
  have h₂ := h₁ (pull_smul (K := K) G)
  have h₃ := h₂ (forward_smul e)
  exact h₃

include hr hd in
theorem old_faithful [IsLocalRing V] [Algebra ℂ V]
    (hi : Function.Injective (algebraMap V K)) (x y : ringOf F)
    (hx : x ∈ actualStablePowerPiece F d)
    (hy : y ∈ actualStablePowerPiece F d)
    (he : oldToGeneric F G k h e x = oldToGeneric F G k h e y) : x = y := by
  have hs := join_faithful (pull F t) (forward e) (raiseSection W k h) (forward_injective e)
      (raiseSection_embedding W k h).injective he
  exact pull_equal F hi hr hd x y hx hy hs

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
