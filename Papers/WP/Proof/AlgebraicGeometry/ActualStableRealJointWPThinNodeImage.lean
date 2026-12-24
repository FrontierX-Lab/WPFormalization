import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeTopology

/-! The image of a neighborhood contains a uniform bidisk on the moving hyperbola. -/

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

open Metric

variable {R : Type} [CommRing R] (a : R)
local notation "N" => NodeTensor.CoordinateRing R a
local notation "P" => Point (Spec (CommRingCat.of (N)))
local notation "V" => Point (Spec (CommRingCat.of R))

theorem model_exists (u : V) (x y : ℂ) (he : x * y = pull u a) :
    ∃ w : P, w ≫ relativeAffineNodeProjection a = u ∧
      pull w (first a) = x ∧ pull w (second a) = y := by
  obtain ⟨f,hf,h₁,h₂⟩ := node_map a (pull u) x y he
  refine ⟨sp f,?_,?_,?_⟩
  · apply Spec.preimage_injective
    rw [Spec.preimage_comp,sp,relativeAffineNodeProjection,Spec.preimage_map,Spec.preimage_map]
    exact CommRingCat.hom_ext hf
  · rw [pull,sp,Spec.preimage_map]
    exact h₁
  rw [pull,sp,Spec.preimage_map]
  exact h₂

theorem model_image (t : P) (hx : pull t (first a) = 0) (hy : pull t (second a) = 0)
    {Q : P → Prop} (h : ∀ᶠ w in around t, Q w) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ u in around (t ≫ relativeAffineNodeProjection a),
      ∀ x y : ℂ, ‖x‖ < r → ‖y‖ < r → x * y = pull u a →
        ∃ w : P, Q w ∧ w ≫ relativeAffineNodeProjection a = u ∧
          pull w (first a) = x ∧ pull w (second a) = y := by
  let l := relativeAffineNodeProjection a
  let L := around (t ≫ l) ×ˢ 𝓝 (0 : ℂ) ×ˢ 𝓝 (0 : ℂ)
  let f : P → (V) × ℂ × ℂ := fun w => (w ≫ l,pull w (first a),pull w (second a))
  have ht : Tendsto id (comap f L) (around t) := by
    have hu : Tendsto f (comap f L) L := tendsto_comap
    apply tendsto_around.mpr
    apply node_limit a
    · exact tendsto_around.mp (tendsto_fst.comp hu)
    · rw [hx]
      exact tendsto_fst.comp (tendsto_snd.comp hu)
    rw [hy]
    exact tendsto_snd.comp (tendsto_snd.comp hu)
  obtain ⟨E,hE,hf⟩ := (show {w | Q w} ∈ comap f L from ht.eventually h)
  obtain ⟨U,hU,A,hA,h₀⟩ := eventually_prod_iff.mp (show ∀ᶠ y in L, y ∈ E from hE)
  obtain ⟨B,hB,C,hC,h₁⟩ := eventually_prod_iff.mp hA
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [hU] with u hu x y h₁' h₂' hxy
  obtain ⟨w,hw,hw₁,hw₂⟩ := model_exists a u x y hxy
  refine ⟨w,hf ?_,hw,hw₁,hw₂⟩
  change f w ∈ E
  unfold f l
  rw [hw,hw₁,hw₂]
  exact h₀ hu (h₁ (hr' (mem_ball_zero_iff.mpr (lt_min_iff.mp h₁').1))
    (hs' (mem_ball_zero_iff.mpr (lt_min_iff.mp h₂').2)))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
