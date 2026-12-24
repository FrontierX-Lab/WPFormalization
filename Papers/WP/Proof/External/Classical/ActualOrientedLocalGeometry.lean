import Papers.WP.Proof.External.Classical.ActualWPPrimitiveFromJumps
import Papers.WP.Proof.External.Classical.ActualFinitenessFromLocalDensities

/-! Oriented finite sheets, local gauge laws and coordinate densities determine the
measured Chern atlas including Stokes, all primitives and finiteness of every slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.External.TopPairing

open WP.Geometry.Cohomology WP.AlgebraicGeometry MeasureTheory Set Filter
open scoped ContDiff _root_.Topology

variable {g n : ℕ} {Q : (Fin n → ℝ) → Type} [∀ L, MeasurableSpace (Q L)]

set_option synthInstance.maxHeartbeats 160000 in
-- The finite overlap group and the quotient ring are dependent on the chosen charts.
set_option maxHeartbeats 3000000 in
-- The same representative is used by the comparison and actual weighted pairing.
def OrientedLocalGeometry (D : DMClasses.{0} g n) (ν : ∀ L, Measure (Q L)) : Prop :=
  ∃ (ι A : Type) (_ : Fintype ι)
    (C : OpenSmoothChartArrows ι A (RealChartPoint (2 * WP.dimension g n)))
    (P : OpenAtlasIntegralCutoff C)
    (G : ι → Type) (K : ι → ι → Type)
    (_ : ∀ i, Fintype (G i)) (_ : ∀ i, Nonempty (G i))
    (_ : ∀ i j, Fintype (K i j)) (_ : ∀ i j, Nonempty (K i j))
    (W : ι → ι → Set (RealChartPoint (2 * WP.dimension g n))) (hW : ∀ i j, IsOpen (W i j))
    (L : ∀ i j, FiniteQuotientOverlapLift (G i) (K i j) (W i j) (C.chart i))
    (R : ∀ i j, FiniteQuotientOverlapLift (G j) (K i j) (W i j) (C.chart j))
    (ρ : ι → ι → RealChartPoint (2 * WP.dimension g n) → ℝ)
    (hOne : ∀ i x, x ∈ C.chart i → ∑ j, ρ i j x = 1)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (ρ i j) (C.chart i))
    (hArrow : ∀ i j (s : (L i j).Sheet) (t : (R i j).Sheet), ∃ a : A,
      C.source a = i ∧ C.target a = j ∧
      (∀ x ∈ W i j, (L i j).map s x ∈ C.overlap a) ∧
      (∀ x ∈ W i j, C.arrow a ((L i j).map s x) = (R i j).map t x) ∧
      (∀ y ∈ C.overlap a, P.weight i y = ρ j i (C.arrow a y)) ∧
      (∀ y ∈ C.overlap a, ρ i j y = P.weight j (C.arrow a y)))
    (hLeftSupport : ∀ i j x, x ∈ C.chart i \ (⋃ s, (L i j).map s '' W i j) → ρ i j x = 0)
    (hRightSupport : ∀ i j x, x ∈ C.chart j \ (⋃ t, (R i j).map t '' W i j) →
      ρ j i =ᶠ[𝓝 x] 0)
    (B : OpenComplexLineFrames C) (T : OpenComplexLineConnection C B)
    (M : Fin n → OpenComplexLineFrames C) (conn : ∀ i, OpenComplexLineConnection C (M i))
    (w : C.closedForms 2)
    (p : LocalGaugePotential C w.val ((2 * Real.pi ^ 2) • lineGaugeJump B)),
    D = actualOrbifoldChernPairing P G K W hW L R ρ hOne hSmooth hArrow
      hLeftSupport hRightSupport T conn w (cusp_form_primitive T w p).choose
      (cusp_form_primitive T w p).choose_spec ∧
    ∀ l : Fin n → ℝ, (∀ i, 0 ≤ l i) →
      ∃ Ω : C.closedForms 2,
        Nonempty (LocalGaugePotential C (Ω.val - w.val)
          (∑ i, (l i ^ 2 / 2) • lineGaugeJump (M i))) ∧
        P.QuotientChartDensity G (ν l) (C.symplecticPower Ω (dimension g n)).val
          (dimension g n).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- The finite groups are obtained from the witnesses in the local geometry.
set_option maxHeartbeats 4000000 in
-- Unfold the weighted pairing only once when extracting the measured atlas.
theorem OrientedLocalGeometry.measured {D : DMClasses.{0} g n} {ν : ∀ L, Measure (Q L)}
    (H : OrientedLocalGeometry D ν) : MeasuredChernAtlas D ν := by
  obtain ⟨ι, A, _, C, P, G, K, _, _, _, _, W, hW, L, R, ρ, ho, hs, ha, hl, hr,
    B, T, M, J, w, p, hD, hν⟩ := H
  have hS := actualOrbifoldIntegral_exact P G K W hW L R ρ ho hs ha hl hr
  refine ⟨ι, A, inferInstance, C, P, G, inferInstance, inferInstance,
    hS, B, T, M, J, w, (cusp_form_primitive T w p).choose,
    (cusp_form_primitive T w p).choose_spec, hD, ?_⟩
  intro l h
  obtain ⟨Ω, ⟨q⟩, hm⟩ := hν l h
  obtain ⟨ξ, he⟩ := length_slice_primitive J w Ω l q
  obtain ⟨hf, hc⟩ := P.finite_and_localComparison G (ν l) _ _ hm
  exact ⟨hf, Ω, ξ, he, hc⟩

end WP.External.TopPairing
