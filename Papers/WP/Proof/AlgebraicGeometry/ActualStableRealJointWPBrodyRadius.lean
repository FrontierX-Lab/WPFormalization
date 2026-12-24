import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyNoBubble
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyRescale

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g n)
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable [IsAffine Y] [IsLocallyNoetherian Y] (q : Y ⟶ k₀) [LocallyOfFiniteType q]
    (A : Panels C.prestable.curve) {u : I → Point Y} {v : Point Y}
    {D : I → ℂ → Point C.prestable.curve}

local notation "p₀" => (π₀) ≫ q
local notation "K₀" => closedBall (0 : ℂ) 1

theorem radius [IsClosedImmersion v] (hr : 2 < 2 * g + n)
    {B : ℝ} (hv : PointLimit u L v)
    (hc : ∀ t : Rational (p₀), t.val ≫ (π₀) = v → ∃ j, t.val ∈ A.region (p₀) j B)
    (h : ∀ᶠ i in L, ∀ z ∈ K₀, Plot (D i) z ∧
      (D i z ≫ (p₀) = 𝟙 _ ∧ D i z ≫ (π₀) = u i ∧ Ordinary C (D i z)) ∧
      ∃ j, D i z ∈ A.region (p₀) j B) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ i in L, ∃ j, ∀ z ∈ ball (0 : ℂ) r,
      D i z ∈ A.region (p₀) j B := by
  have hh : ∀ᶠ t in L ×ˢ (atTop : Filter ℝ), ∀ s : ℝ, 0 < s → t.2 * s < 1 →
      ∃ j, ∀ z ∈ ball (0 : ℂ) s, D t.1 z ∈ A.region (p₀) j B := by
    apply le_principal_iff.mp
    apply le_iff_ultrafilter.mpr
    intro l hl
    apply le_principal_iff.mpr
    by_contra hn
    have hs := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
    simp only [not_forall] at hs
    have h₀ : Tendsto (fun t : I × ℝ => t.1) (l : Filter (I × ℝ)) L :=
      tendsto_fst.mono_left hl
    have hv' : PointLimit (fun t : I × ℝ => u t.1) (l : Filter (I × ℝ)) v :=
      fun s => (hv s).comp h₀
    obtain ⟨F,a,ha,ha'⟩ := A.rescale (π₀) q (D := fun t : I × ℝ => D t.1)
      (P := fun _ => Ordinary C)
      hv' hc (N := fun t : I × ℝ => t.2) (tendsto_snd.mono_left hl)
      ((h₀.eventually h).and (hs.mono fun _ ⟨s,hs₁,hs₂,hs₃⟩ =>
        ⟨s,hs₁,hs₂,not_exists.mp hs₃⟩))
    have he : Approaches (Ordinary C) F l a := by
      refine ⟨ha,fun z => (ha' z).1,fun z => (ha' z).2.2.1,fun z => ?_⟩
      filter_upwards [((ha' z).2.2.2).prod_mk (ball_mem_nhds z (by positivity :
        (0 : ℝ) < 1 / 2))] with t ht
      exact ht.1 _ ht.2
    exact no_bubble C he (fun z => (ha' z).2.1) hr
  obtain ⟨s,hs,t,ht,h₁⟩ := eventually_prod_iff.mp hh
  obtain ⟨N,hN,hN'⟩ := (ht.and (eventually_ge_atTop 1)).exists
  have hn : 0 < N := by linarith
  have hp : 0 < N + 1 := by positivity
  refine ⟨1 / (N + 1),by positivity,(div_le_iff₀ hp).mpr (by linarith),?_⟩
  filter_upwards [hs] with i hi
  apply h₁ hi hN _ (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ hp]
  linarith

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
