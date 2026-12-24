import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicFanEquiv
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicFanLogRatios
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFoldedRadialVariation

/-! On the actual strict locus the physical fan pairing is the fixed
alternating form in the literal intrinsic cubic log-ratio coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff BigOperators
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot FiniteForestCoding

private theorem finite_cubic_cyclic_pair_rotate (u v : Fin 3 → ℝ) (r : Fin 3) :
    actualOriginCyclicLogLambdaPair u v =
      actualOriginCyclicLogLambdaPair (fun k => u (k-r)) (fun k => v (k-r)) := by
  fin_cases r
  · rfl
  · change -2 * ((u 0*v 1-u 1*v 0) + (u 1*v 2-u 2*v 1) + (u 2*v 0-u 0*v 2)) =
      -2 * ((u 2*v 0-u 0*v 2) + (u 0*v 1-u 1*v 0) + (u 1*v 2-u 2*v 1))
    ring
  · change -2 * ((u 0*v 1-u 1*v 0) + (u 1*v 2-u 2*v 1) + (u 2*v 0-u 0*v 2)) =
      -2 * ((u 1*v 2-u 2*v 1) + (u 2*v 0-u 0*v 2) + (u 0*v 1-u 1*v 0))
    ring

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)

local notation "S" => R.val.cusps
local notation "o" => Fin.last (s.numLeaves + 1)
local notation "Cell" => ActualOriginQuotientFanCell S o

set_option maxHeartbeats 1000000 in
-- Differentiation uses the exact marked words and the original cubic coordinate.
private theorem actual_finite_wp_positive_fan_variation
    (p : ActualOriginPositiveFanCell S o) (c : CubicIndex s) (g : (S).lift.group) (r : Fin 3)
    (hMatch : ∀ k, finiteOriginKleinTileCorner ⟨⟨s, x⟩, hx⟩ R.val
        (actualCubicVertex ⟨s, x⟩ c, g) (k + r) = actualOriginQuotientFanVertex S o (.inl p) k)
    (j : Fin 3 → Fin (s.numLeaves + 2)) (b : Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (b k) 1) =
      actualOriginQuotientFanVertex S o (.inl p) k)
    (a : ℝ → Coordinates s) (ha : ContDiffAt ℝ 1 a 0)
    (ha₀ : a 0 = bcFiniteForestLogLambdaRatios s x)
    (hNear : ∀ᶠ t in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      a t = bcFiniteForestLogLambdaRatios s y) :
    let w (k : Fin 3) := b k * actualFiniteShapePeripheralWord R.val (j k) * (b k)⁻¹
    let l (k : Fin 3) :=
      deriv (fun t => actualFiniteShapeUnitLogLambda s (a t) (w k) (w (k+1))) 0
    (deriv a 0) (actualFiniteCubicCoordinateEquiv s c) = (l (1-r)-l (0-r),l (2-r)-l (0-r)) := by
  intro w l
  let J := actualFiniteCubicCoordinateEquiv s c
  let F (t : ℝ) (k : Fin 3) := actualFiniteShapeUnitLogLambda s (a t) (w (k-r)) (w (k+1-r))
  have hRead : (fun t => a t J) =ᶠ[𝓝 0]
      (fun t => (F t 1 - F t 0,F t 2 - F t 0)) := by
    filter_upwards [hNear] with t ht
    obtain ⟨y,hy,T,hY⟩ := ht
    simpa only [F,J,hY] using
      (actual_finite_wp_cubic_fan_log_ratio_readout hx R o p c g r hMatch j b hPole y hy T).1
  have hPos := (actual_finite_wp_cubic_fan_log_ratio_readout
    hx R o p c g r hMatch j b hPole x hx R).2
  have hD (k : Fin 3) : HasDerivAt (fun t => F t k) (l (k-r)) 0 := by
    have he : k+1-r = k-r+1 := by abel
    have hGood : ContDiffAt ℝ 1
        (fun z => actualFiniteShapeUnitLogLambda s z (w (k-r)) (w (k-r+1))) (a 0) := by
      rw [ha₀]
      exact actual_finite_shape_unit_log_lambda_contDiffAt s _ _ _ (hPos (k-r))
    have hComp := (hGood.comp 0 ha).differentiableAt (by norm_num)
    simpa only [F,l,he,Function.comp_def] using hComp.hasDerivAt
  have hA : HasDerivAt a (deriv a 0) 0 := (ha.differentiableAt (by norm_num)).hasDerivAt
  have hAJ := hasDerivAt_pi.mp hA J
  have hF := ((hD 1).sub (hD 0)).prodMk ((hD 2).sub (hD 0))
  exact hAJ.unique (hF.congr_of_eventuallyEq hRead)

set_option maxHeartbeats 1400000 in
-- The original finite sum is transported through the literal cubic bijection.
/-- The physical pairing across all original cells is exactly the constant
intrinsic two-by-two form, including any folded triangles of the same surface. -/
theorem actual_finite_wp_cubic_fan_variations_pair_of_valences (hN : 2 ≤ s.numLeaves)
    (h : ActualOriginExactFanValences S o)
    (hf : let _ := (S).discrete; let _ := (S).free; OrbitSurface.area (S).lift.group univ ≠ ⊤)
    (hArea : let _ := (S).discrete; let _ := (S).free;
      (OrbitSurface.area (S).lift.group univ).toReal =
        2 * Real.pi * (((s.numLeaves + 2 : ℕ) : ℝ) - 2))
    [instCell : Fintype Cell]
    (j : Cell → Fin 3 → Fin (s.numLeaves + 2)) (b : Cell → Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ t k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j t k) (b t k) 1) =
      actualOriginQuotientFanVertex S o t k)
    (u v : ℝ → Coordinates s) (hu : ContDiffAt ℝ 1 u 0) (hv : ContDiffAt ℝ 1 v 0)
    (hu₀ : u 0 = bcFiniteForestLogLambdaRatios s x) (hv₀ : v 0 = bcFiniteForestLogLambdaRatios s x)
    (hu' : ∀ᶠ t in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      u t = bcFiniteForestLogLambdaRatios s y)
    (hv' : ∀ᶠ t in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      v t = bcFiniteForestLogLambdaRatios s y) :
    let w (t : Cell) (k : Fin 3) :=
      b t k * actualFiniteShapePeripheralWord R.val (j t k) * (b t k)⁻¹
    let l (a : ℝ → Coordinates s) (t : Cell) (k : Fin 3) :=
      deriv (fun r => actualFiniteShapeUnitLogLambda s (a r) (w t k) (w t (k+1))) 0
    ∑ t, actualOriginCyclicLogLambdaPair (l u t) (l v t) =
      ∑ i : Fin s.numNodes, -2 * (((deriv u 0) i).1 * ((deriv v 0) i).2 -
        ((deriv u 0) i).2 * ((deriv v 0) i).1) := by
  intro w l
  classical
  let P := ActualOriginPositiveFanCell S o
  let N := ActualOriginNullFanCell S o
  let _ : Finite P := Finite.of_injective (Sum.inl : P → Cell) Sum.inl_injective
  let _ : Finite N := Finite.of_injective (Sum.inr : N → Cell) Sum.inr_injective
  let pF : Fintype P := Fintype.ofFinite P
  let nF : Fintype N := Fintype.ofFinite N
  obtain ⟨e,he⟩ := exists_actual_finite_wp_cubic_fan_equiv_of_valences
    ⟨⟨s, x⟩, hx⟩ R.val hN h hf hArea
  let E := e.trans (actualFiniteCubicCoordinateEquiv s)
  let q (t : Cell) := actualOriginCyclicLogLambdaPair (l u t) (l v t)
  let D (i : Fin s.numNodes) := -2 * (((deriv u 0) i).1 * ((deriv v 0) i).2 -
    ((deriv u 0) i).2 * ((deriv v 0) i).1)
  have hZero (t : N) : q (.inr t) = 0 :=
    actual_finite_wp_folded_radial_variations_cancel_of_width hx R o t
      (actual_origin_retained_fan_pair_width_one_of_period_valence S o t (h.2 t.1).le)
      (j (.inr t)) (b (.inr t)) (hPole (.inr t)) u v
  have hPositive (p : P) : q (.inl p) = D (E p) := by
    obtain ⟨g,r,hg⟩ := he p
    have hDu := actual_finite_wp_positive_fan_variation hx R p (e p) g r hg
      (j (.inl p)) (b (.inl p)) (hPole (.inl p)) u hu hu₀ hu'
    have hDv := actual_finite_wp_positive_fan_variation hx R p (e p) g r hg
      (j (.inl p)) (b (.inl p)) (hPole (.inl p)) v hv hv₀ hv'
    change (deriv u 0) (E p) = _ at hDu
    change (deriv v 0) (E p) = _ at hDv
    change actualOriginCyclicLogLambdaPair (l u (.inl p)) (l v (.inl p)) = D (E p)
    rw [finite_cubic_cyclic_pair_rotate _ _ r,actual_origin_log_lambda_cubic_pair]
    change _ = -2 * (((deriv u 0) (E p)).1 * ((deriv v 0) (E p)).2 -
      ((deriv u 0) (E p)).2 * ((deriv v 0) (E p)).1)
    rw [hDu,hDv]
  calc
    ∑ t, q t = ∑ p : P, q (.inl p) := by
      let e₀ : Cell ≃ P ⊕ N := Equiv.refl _
      have hSum := @Fintype.sum_equiv Cell (P ⊕ N) ℝ instCell
        (instFintypeSum P N) _ e₀ q (fun t : P ⊕ N => q t) fun _ => rfl
      have hSplit := @Fintype.sum_sum_type P N ℝ pF nF _ (fun t : P ⊕ N => q t)
      exact hSum.trans (hSplit.trans (by simp only [hZero,Finset.sum_const_zero,add_zero]))
    _ = ∑ p : P, D (E p) := Finset.sum_congr rfl (fun p _ => hPositive p)
    _ = ∑ i, D i := E.sum_comp D

/-- On the generic labelled locus the entire original physical fan
recovers the same constant intrinsic form. -/
theorem actual_finite_wp_cubic_fan_variations_pair (hN : 2 ≤ s.numLeaves)
    (h : ActualOriginGenericLabelledGeometry S)
    (hf : let _ := (S).discrete; let _ := (S).free; OrbitSurface.area (S).lift.group univ ≠ ⊤)
    (hArea : let _ := (S).discrete; let _ := (S).free;
      (OrbitSurface.area (S).lift.group univ).toReal =
        2 * Real.pi * (((s.numLeaves + 2 : ℕ) : ℝ) - 2))
    [instCell : Fintype Cell]
    (j : Cell → Fin 3 → Fin (s.numLeaves + 2)) (b : Cell → Fin 3 → FreeGroup (LeafIndex s))
    (hPole : ∀ t k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j t k) (b t k) 1) =
      actualOriginQuotientFanVertex S o t k)
    (u v : ℝ → Coordinates s) (hu : ContDiffAt ℝ 1 u 0) (hv : ContDiffAt ℝ 1 v 0)
    (hu₀ : u 0 = bcFiniteForestLogLambdaRatios s x) (hv₀ : v 0 = bcFiniteForestLogLambdaRatios s x)
    (hu' : ∀ᶠ t in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      u t = bcFiniteForestLogLambdaRatios s y)
    (hv' : ∀ᶠ t in 𝓝 0, ∃ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (_ : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      v t = bcFiniteForestLogLambdaRatios s y) :
    let w (t : Cell) (k : Fin 3) :=
      b t k * actualFiniteShapePeripheralWord R.val (j t k) * (b t k)⁻¹
    let l (a : ℝ → Coordinates s) (t : Cell) (k : Fin 3) :=
      deriv (fun r => actualFiniteShapeUnitLogLambda s (a r) (w t k) (w t (k+1))) 0
    ∑ t, actualOriginCyclicLogLambdaPair (l u t) (l v t) =
      ∑ i : Fin s.numNodes, -2 * (((deriv u 0) i).1 * ((deriv v 0) i).2 -
        ((deriv u 0) i).2 * ((deriv v 0) i).1) :=
  actual_finite_wp_cubic_fan_variations_pair_of_valences hx R hN
    (actual_origin_generic_labelled_fan_exact_valences S o h) hf hArea j b hPole u v
    hu hv hu₀ hv₀ hu' hv'

end WP.V5.Brownian.BC.FiniteForestGeometry
