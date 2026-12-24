import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLineOpen

/-! Uniform disk in a relative étale line chart centered along a moving section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

open Metric
variable {R : Type} [CommRing R] [IsAffine Z] [IsAffine S] (e : Z ⟶ S)
    (N : Z ⟶ line R) [Etale N]
    (v : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion v] (he : e = N ≫ foot R ≫ v)
    (m : Point Z) (b : Point S → ℂ)

include he in
omit [IsAffine S] in
theorem line_unique :
    ∃ U ∈ around m, ∀ x ∈ U, ∀ y ∈ U, x ≫ e = y ≫ e →
      coordinate (x ≫ N) - b (x ≫ e) = coordinate (y ≫ N) - b (y ≫ e) → x = y := by
  obtain ⟨B,_,_,hb⟩ := affine_branch N m
  refine ⟨_,hb,?_⟩
  intro x hx y hy h h'
  rw [h] at h'
  replace h' := sub_left_inj.mp h'
  have hf : (x ≫ N) ≫ foot R = (y ≫ N) ≫ foot R := by
    apply (cancel_mono v).mp
    simpa only [Category.assoc,he] using h
  have hg : x ≫ N = y ≫ N := by
    simpa only [graph_center] using congrArg₂ graph hf h'
  exact hx.symm.trans ((congrArg B hg).trans hy)

include he in
theorem line_image (hb : b (m ≫ e) = coordinate (m ≫ N))
    (ht : Tendsto b (around (m ≫ e)) (𝓝 (b (m ≫ e)))) (U : Set (Point Z)) (hU : U ∈ around m) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in around (m ≫ e), ∀ a : ℂ, ‖a‖ < r →
      ∃ u ∈ U, u ≫ e = s ∧ coordinate (u ≫ N) - b (u ≫ e) = a := by
  obtain ⟨B,hB,h₁,_⟩ := affine_branch N m
  obtain ⟨D,hD,h₂,_⟩ := affine_branch v ((m ≫ N) ≫ foot R)
  have hw : ((m ≫ N) ≫ foot R) ≫ v = m ≫ e := by simp only [Category.assoc,he]
  rw [hw] at hD h₂
  have hd := (here h₂).2.1
  rw [hD] at hd
  have hc := (here h₁).2.1
  rw [hB] at hc
  let L := around (m ≫ e) ×ˢ 𝓝 (0 : ℂ)
  have hs : Tendsto Prod.fst L (around (m ≫ e)) := tendsto_fst
  have hz : Tendsto Prod.snd L (𝓝 (0 : ℂ)) := tendsto_snd
  have hl := graph_limit (tendsto_around.mp ((tendsto_around.mpr hd).comp hs))
    (hz.add (ht.comp hs))
  rw [zero_add,hb,graph_center] at hl
  have hh := (tendsto_around.mpr hl).eventually (h₁.and ((tendsto_around.mpr hc).eventually hU))
  obtain ⟨A,hA,C,hC,h⟩ := eventually_prod_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨r,hr,?_⟩
  filter_upwards [hA,h₂] with s h₃ h₄ a ha
  let z := graph (D s) (a + b s)
  have h₅ : B z ≫ N = z ∧ B z ∈ U := (h h₃ (hr' (mem_ball_zero_iff.mpr ha))).imp
    (fun h₆ => h₆.1) id
  have h₇ : B z ≫ e = s := by
    rw [he,← Category.assoc,h₅.1,← Category.assoc,graph_foot,h₄.1]
  exact ⟨B z,h₅.2,h₇,by rw [h₅.1,h₇,graph_value,add_sub_cancel_right]⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
