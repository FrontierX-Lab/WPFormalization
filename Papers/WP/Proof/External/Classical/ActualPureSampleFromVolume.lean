import Papers.WP.Proof.External.Classical.ActualSectionPowerEquivalence

/-! A leading coefficient on the original unscaled ray suffices for the
sample, whatever positive tensor power gives the projective charts. -/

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
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d : ℕ} {a : ℝ}

def RayVolume (q : W ⟶ Spec (CommRingCat.of K)) (L M : W.Modules)
    (I : B →ₗ[ℝ] ℝ) (x y : B) (a : ℝ) (d u : ℕ) : Prop :=
  Tendsto (fun n : ℕ => sections q (ray L M u 1) n / (n : ℝ) ^ d) atTop
    (𝓝 (a * I (((u : ℝ) • x + y) ^ d) / d.factorial))

theorem RayVolume.multiple (h : RayVolume q L M I x y a d u)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M) (hk : 0 < k) :
    Tendsto (fun n : ℕ => sections q (ray L M u k) n / (n : ℝ) ^ d) atTop
      (𝓝 ((k : ℝ) ^ d * a * I (((u : ℝ) • x + y) ^ d) / d.factorial)) := by
  have ht : Tendsto (fun n => n * k) atTop atTop :=
    tendsto_atTop.2 fun N => eventually_multiple (eventually_ge_atTop N) hk
  unfold RayVolume at h
  rw [mul_assoc, mul_div_assoc]
  apply ((h.comp ht).const_mul ((k : ℝ) ^ d)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [Function.comp_apply, sections_ray q hl hm u k, Nat.cast_mul, mul_pow]
  field_simp

theorem RayVolume.sample
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (h : RayVolume q L M I x y a d u) (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hw : topologicalKrullDim W ≤ ↑d) (hk : 0 < k)
    (hg : HasGeneratedCharts q (ray L M u k)) :
    PureSample q L M I x y a d u := by
  have he := tendsto_nhds_unique (pure_volume hg hw) (h.multiple hl hm hk)
  exact ⟨k, hk, hg, (div_left_inj' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))).mp he⟩


end GradedSections
end WP.NefFoundations
