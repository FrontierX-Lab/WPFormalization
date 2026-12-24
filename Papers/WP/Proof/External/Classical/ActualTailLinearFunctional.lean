import Papers.WP.Proof.External.Classical.ActualEulerGridExact

/-! Apply one linear functional to all ranks, retaining every eventual
constant. No analytic convergence assumption is made for unbounded ranks. -/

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

/-- A functional for which finitely many initial terms are irrelevant. -/
structure Tail where
  map : (ℕ → ℝ) →ₗ[ℝ] ℝ
  constant : ∀ {f : ℕ → ℝ} {r : ℝ}, (∀ᶠ n : ℕ in atTop, f n = r) → map f = r

theorem tail_exists : Nonempty Tail := by
  let S : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f | ∀ᶠ n : ℕ in atTop, f n = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro f g hf hg
        filter_upwards [hf, hg] with n hn hm
        simp only [Pi.add_apply, hn, hm, zero_add]
      smul_mem' := by
        intro r f hf
        filter_upwards [hf] with n hn
        simp only [Pi.smul_apply, hn, smul_zero] }
  have h : (1 : ℕ → ℝ) ∉ S := by
    intro h
    obtain ⟨n, hn⟩ := (show ∀ᶠ n : ℕ in atTop, (1 : ℝ) = 0 from h).exists
    exact one_ne_zero hn
  obtain ⟨g, hg, hs⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨⟨(g 1)⁻¹ • g, fun {f r} he => ?_⟩⟩
  have hm : f - r • (1 : ℕ → ℝ) ∈ S := by
    filter_upwards [he] with n hn
    simp [hn]
  have h0 : g (f - r • (1 : ℕ → ℝ)) = 0 := hs hm
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul] at h0
  rw [LinearMap.smul_apply, smul_eq_mul, h0, mul_comm r, inv_mul_cancel_left₀ hg]

theorem Tail.congr (J : Tail) {f g : ℕ → ℝ} (h : f =ᶠ[atTop] g) : J.map f = J.map g := by
  rw [← sub_eq_zero, ← map_sub]
  apply J.constant
  filter_upwards [h] with n hn
  exact sub_eq_zero.mpr hn

end Bivariate
end WP.NefFoundations
