import Papers.WP.Proof.External.Classical.ActualTopNumberPair

/-! The intrinsic mixed degree. It is defined by restriction of the rank
table with the second line as polarization and computes with every other one. -/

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


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter

variable {L M A : W.Modules} {d : ℕ} {R S : Scheme.{0}} {t : T ⟶ W} {i : R ⟶ T}
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (ha : HasGeneratedCharts q A) (hl : HasGeneratedCharts q L) (hm : HasGeneratedCharts q M)
    (hw : topologicalKrullDim W ≤ ↑d)


omit [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W] in
theorem TopNumber.unique {x y m k : ℕ} (h : TopNumber q A L M t x y m)
    (g : TopNumber q A L M t x y k) : m = k := by
  obtain ⟨n, a, b⟩ := ((h 0 0).and (g 0 0)).exists
  exact Nat.cast_injective (R := ℝ) (a.symm.trans b)

def mixedDegree (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules) (x y : ℕ) : ℕ :=
  sInf {m | TopNumber q M L M (𝟙 W) x y m}

include ha hl hm hw

theorem mixedDegree_spec {x y : ℕ} (h : x + y = d) :
    TopNumber q A L M (𝟙 W) x y (mixedDegree q L M x y) := by
  obtain ⟨m, a, b⟩ := top_pair ha hl hm hw hm x y (𝟙 W) (h.symm ▸ hw)
  have hm' : TopNumber q M L M (𝟙 W) x y (mixedDegree q L M x y) :=
    Nat.sInf_mem (s := {n | TopNumber q M L M (𝟙 W) x y n}) ⟨m, b⟩
  rw [hm'.unique b]
  exact a

theorem mixedDegree_ranks {x y : ℕ} (h : x + y = d) (p r : ℕ) :
    ∀ᶠ n : ℕ in atTop, diff (translateGrid p r (ranks q (lineDual A) L M n)) x y =
      mixedDegree q L M x y := by
  filter_upwards [mixedDegree_spec ha hl hm hw h p r] with n hn
  rwa [flagRanks_id] at hn

theorem mixedDegree_origin {x y : ℕ} (h : x + y = d) :
    ∀ᶠ n : ℕ in atTop, diff (ranks q (lineDual A) L M n) x y = mixedDegree q L M x y := by
  have h0 (f : ℕ → ℕ → ℝ) : translateGrid 0 0 f = f := by
    funext b c
    simp [translateGrid]
  simpa only [h0] using mixedDegree_ranks ha hl hm hw h 0 0


end GradedSections
end WP.NefFoundations
