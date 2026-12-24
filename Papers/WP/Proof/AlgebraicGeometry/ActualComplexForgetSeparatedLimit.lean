import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchBiholomorphic

/-! Limits of arbitrary moving points in the same separated family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

theorem separated_limit {W B T : Scheme.{0}} [IsAffine B] [IsAffine W]
    (p : T ⟶ B) [IsSeparated p] (r : W ⟶ T) {I : Type} {l : Ultrafilter I}
    {u v : I → Point W} {x y : Point W}
    (hu : PointLimit u l x) (hv : PointLimit v l y)
    (he : ∀ᶠ i in (l : Filter I), u i ≫ r = v i ≫ r) :
    x ≫ r = y ≫ r := by
  let f := pullback.mapDesc r r p
  let _ : IsAffine (pullback r r) := isAffine_of_isAffineHom f
  classical
  have ha : ∀ᶠ i in (l : Filter I), ∃ b : Point (pullback r r),
      b ≫ pullback.fst r r = u i ∧
      b ≫ pullback.snd r r = v i :=
    he.mono fun i h => ⟨pullback.lift _ _ h,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩
  let _ : Nonempty (Point (pullback r r)) := ⟨ha.exists.choose_spec.choose⟩
  let b := fun i => Classical.epsilon fun w : Point (pullback r r) =>
    w ≫ pullback.fst r r = u i ∧
    w ≫ pullback.snd r r = v i
  have hb : ∀ᶠ i in (l : Filter I), b i ≫ pullback.fst r r = u i ∧
      b i ≫ pullback.snd r r = v i :=
    ha.mono fun _ h => Classical.epsilon_spec h
  have h := finite_pair_limit (w := b) (l := l) (x := x) (y := y) f
  have h₁ : f ≫ pullback.fst (r ≫ p) (r ≫ p) = pullback.fst r r := by simp [f]
  have h₂ : f ≫ pullback.snd (r ≫ p) (r ≫ p) = pullback.snd r r := by simp [f]
  rw [h₁,h₂] at h
  obtain ⟨w,_,h₃,h₄⟩ := h (hu.congr (hb.mono fun _ h => h.1.symm))
    (hv.congr (hb.mono fun _ h => h.2.symm))
  rw [← h₃,← h₄,Category.assoc,Category.assoc,pullback.condition]

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
