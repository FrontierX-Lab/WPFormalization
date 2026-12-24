import Papers.WP.Proof.External.Classical.ActualDualTwistHilbert

/-! Synchronize the two affine chart systems after choosing their
positive multiples independently. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {I : A →ₗ[ℝ] ℝ} {x y z : A} {a : ℝ} {J : ℕ → A →ₗ[ℝ] ℝ}


theorem generated_iso (h : HasGeneratedCharts q L) (e : M ≅ L) : HasGeneratedCharts q M := by
  intro x
  obtain ⟨U, hu, he⟩ := h x
  exact ⟨U, hu, he.precompose e.hom
    ((SheafOfModules.overFunctor W.ringCatSheaf U).mapIso e) rfl⟩

theorem ray_multiple (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    {m s k : ℕ} (g : HasGeneratedCharts q (ray L M m s)) (hk : 0 < k) :
    HasGeneratedCharts q (ray L M m (s * k)) := by
  apply generated_iso (g.positive hk)
  have he := (frame_power_grid hl hm (hasUnitFrames_unit W) (s * m) (s * 1) k).some
  change (grid L M (s * k * m) (s * k * 1)).obj (unit W) ≅ _
  rw [show s * k * m = s * m * k by ring, show s * k * 1 = s * 1 * k by ring]
  exact he.symm

/-- The original second inverse line need only have a generated multiple. -/
def GeneratedPower (q : W ⟶ Spec (CommRingCat.of K)) (M : W.Modules) : Prop :=
  ∃ s : ℕ, 0 < s ∧ HasGeneratedCharts q ((powerStep M s).obj (unit W))

theorem synchronize_rays (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (g : GeneratedPower q M)
    (hg : ∀ N : ℕ, ∃ m s : ℕ, N ≤ m ∧ 0 < s ∧ HasGeneratedCharts q (ray L M m s)) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ s : ℕ, 0 < s ∧
      HasGeneratedCharts q (ray L M m s) ∧ HasGeneratedCharts q (ray L M 0 s) := by
  obtain ⟨k, hk, gk⟩ := g
  have h₀ : HasGeneratedCharts q (ray L M 0 k) := by
    unfold ray pencilInverseLine
    rw [Nat.mul_zero, Nat.mul_one]
    exact gk
  intro N
  obtain ⟨m, s, hn, hs, gs⟩ := hg N
  exact ⟨m, hn, s * k, Nat.mul_pos hs hk, ray_multiple hl hm gs hk,
    by rw [Nat.mul_comm]; exact ray_multiple hl hm h₀ hs⟩

end Bivariate
end WP.NefFoundations
