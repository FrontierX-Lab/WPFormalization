import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFiniteComparisonLimits
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyExtract

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

variable {T : Scheme.{0}}

def Converges (a : I → Point X) (L : Filter I) (x : Point X) : Prop :=
  ∃ (S : Scheme.{0}) (_ : IsAffine S) (r : S ⟶ X) (b : I → Point S) (y : Point S),
    PointLimit b L y ∧ y ≫ r = x ∧ ∀ᶠ i in L, b i ≫ r = a i

theorem separated [IsAffine T] [IsAffine W] [IsAffine Y] (p : X ⟶ Y) [IsSeparated p]
    (j : W ⟶ X) (k : T ⟶ X) {l : Ultrafilter I}
    {u : I → Point W} {v : I → Point T} {x : Point W} {y : Point T}
    (hu : PointLimit u l x) (hv : PointLimit v l y)
    (he : ∀ᶠ i in (l : Filter I), u i ≫ j = v i ≫ k) :
    x ≫ j = y ≫ k := by
  let f := pullback.mapDesc j k p
  let _ : IsAffine (pullback j k) := isAffine_of_isAffineHom f
  classical
  have ha : ∀ᶠ i in (l : Filter I), ∃ b : Point (pullback j k),
      b ≫ pullback.fst j k = u i ∧
      b ≫ pullback.snd j k = v i :=
    he.mono fun i h => ⟨pullback.lift _ _ h,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _⟩
  let _ : Nonempty (Point (pullback j k)) := ⟨ha.exists.choose_spec.choose⟩
  let b := fun i => Classical.epsilon fun w : Point (pullback j k) =>
    w ≫ pullback.fst j k = u i ∧
    w ≫ pullback.snd j k = v i
  have hb : ∀ᶠ i in (l : Filter I), b i ≫ pullback.fst j k = u i ∧
      b i ≫ pullback.snd j k = v i :=
    ha.mono fun _ h => Classical.epsilon_spec h
  have h := finite_pair_limit (w := b) (l := l) (x := x) (y := y) f
  have h₁ : f ≫ pullback.fst (j ≫ p) (k ≫ p) = pullback.fst j k := by simp [f]
  have h₂ : f ≫ pullback.snd (j ≫ p) (k ≫ p) = pullback.snd j k := by simp [f]
  rw [h₁,h₂] at h
  obtain ⟨w,_,h₃,h₄⟩ := h ((hu).congr (hb.mono fun _ h => h.1.symm))
    ((hv).congr (hb.mono fun _ h => h.2.symm))
  rw [← h₃,← h₄,Category.assoc,Category.assoc,pullback.condition]

theorem Converges.unique [IsAffine Y] (p : X ⟶ Y) [IsSeparated p] {l : Ultrafilter I}
    {a : I → Point X} {x y : Point X} (hx : Converges a l x) (hy : Converges a l y) :
    x = y := by
  obtain ⟨S,hS,r,b,u,hb,rfl,hu⟩ := hx
  obtain ⟨T,hT,s,c,v,hc,rfl,hv⟩ := hy
  exact separated p r s hb hc ((hu.and hv).mono fun _ h => h.1.trans h.2.symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
