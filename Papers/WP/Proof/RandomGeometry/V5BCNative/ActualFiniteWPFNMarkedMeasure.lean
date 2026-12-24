import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFNIntrinsicInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMarkedChartMeasure

/-! Exact physical cuff contractions give the coefficient of marked
Weil–Petersson measure on the original finite intrinsic chart pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped BigOperators ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)
local notation "I(" g ", " n ")" => Fin (pantsDimension g n)
local notation "FNFlat(" g ", " n ")" => ((I(g, n) ⊕ I(g, n)) → ℝ)

/-- Choose the first log lambda as a zero representative of each
differential of the two original log ratios. -/
private def actualFiniteWPFlatLogLambdaLift (s : Shape) (x : Flat(s))
    (j : Fin s.numNodes) (k : Fin 3) : ℝ :=
  if k = 0 then 0 else if k = 1 then x (0,j) else x (1,j)

private theorem actual_finite_wp_flat_log_lift_pair (s : Shape) (x y : Flat(s)) :
    (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' x y =
      ∑ j, actualOriginCyclicLogLambdaPair
        (actualFiniteWPFlatLogLambdaLift s x j) (actualFiniteWPFlatLogLambdaLift s y j) := by
  let E := actualFiniteWPLogPairFlat s
  have h := actual_finite_wp_log_pair_flat_bilin s (E.symm x) (E.symm y)
  rw [show actualFiniteWPLogPairFlat s (E.symm x) = x from E.apply_symm_apply x,
    show actualFiniteWPLogPairFlat s (E.symm y) = y from E.apply_symm_apply y] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_origin_log_lambda_cubic_pair]
  change _ = -2 * ((x (0,j) - 0) * (y (1,j) - 0) - (x (1,j) - 0) * (y (0,j) - 0))
  simp only [sub_zero]
  rfl

/-- The unit coordinate vector of an original marked length or twist slot. -/
def actualMarkedFNUnitColumn {g n : ℕ} (b : I(g, n) ⊕ I(g, n)) : FNCoordinateSpace g n :=
  match b with
  | .inl i => (Pi.single i 1,0)
  | .inr i => (0, Pi.single i 1)

private def actual_marked_fn_inverse_logs {g n : ℕ} (s : Shape)
    (G : Flat(s) ≃L[ℝ] FNCoordinateSpace g n) (b : I(g, n) ⊕ I(g, n)) :=
  actualFiniteWPFlatLogLambdaLift s (G.symm (actualMarkedFNUnitColumn b))

private theorem actual_marked_fn_inverse_logs_column {g n : ℕ} (s : Shape)
    (G : Flat(s) ≃L[ℝ] FNCoordinateSpace g n) (a : Fin 2 × Fin s.numNodes)
    (b : I(g, n) ⊕ I(g, n)) :
    actualOriginLogRatioVariationMatrix (actual_marked_fn_inverse_logs s G) a b =
      G.symm (actualMarkedFNUnitColumn b) a := by
  obtain ⟨k,j⟩ := a
  fin_cases k
  · change G.symm (actualMarkedFNUnitColumn b) (0,j) - 0 = _
    exact sub_zero _
  · change G.symm (actualMarkedFNUnitColumn b) (1,j) - 0 = _
    exact sub_zero _

private theorem actual_marked_fn_inverse_logs_contractions {g n : ℕ} (s : Shape)
    (G : Flat(s) ≃L[ℝ] FNCoordinateSpace g n) (V : I(g, n) → Flat(s)) (ε : I(g, n) → ℝ)
    (hV : ∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0, Pi.single i 1))
    (hPair : ∀ i v,
      (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
        -ε i * (G v).1 i) :
    let v := actual_marked_fn_inverse_logs s G
    (∀ i, (ε i)^2 = 1) ∧
    (∀ i j : I(g, n), ∑ t, actualOriginCyclicLogLambdaPair (v (.inr i) t) (v (.inl j) t) =
      -(Matrix.diagonal ε) i j) ∧
    ∀ i j : I(g, n), ∑ t, actualOriginCyclicLogLambdaPair (v (.inr i) t) (v (.inr j) t) = 0 := by
  intro v
  let W (b : I(g, n) ⊕ I(g, n)) := G.symm (actualMarkedFNUnitColumn b)
  have hWi (i : I(g, n)) : W (.inr i) = V i := by
    apply G.injective
    rw [show G (W (.inr i)) = (0, Pi.single i 1) from G.apply_symm_apply _,(hV i).2]
  have hW (b : I(g, n) ⊕ I(g, n)) : G (W b) = actualMarkedFNUnitColumn b :=
    G.apply_symm_apply _
  refine ⟨fun i => ?_,fun i j => ?_,fun i j => ?_⟩
  · rcases (hV i).1 with he | he <;> rw [he] <;> norm_num
  · change (∑ t, actualOriginCyclicLogLambdaPair
        (actualFiniteWPFlatLogLambdaLift s (W (.inr i)) t)
        (actualFiniteWPFlatLogLambdaLift s (W (.inl j)) t)) = _
    rw [←actual_finite_wp_flat_log_lift_pair,hWi i,hPair,hW]
    change -ε i * (Pi.single j 1 : I(g, n) → ℝ) i = -(Matrix.diagonal ε) i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  · change (∑ t, actualOriginCyclicLogLambdaPair
        (actualFiniteWPFlatLogLambdaLift s (W (.inr i)) t)
        (actualFiniteWPFlatLogLambdaLift s (W (.inr j)) t)) = _
    rw [←actual_finite_wp_flat_log_lift_pair,hWi i,hPair,hW]
    simp [actualMarkedFNUnitColumn]

/-- For the actual inverse marked FN differential the absolute determinant
is the reciprocal of two to the number of original cubics. -/
theorem actual_finite_wp_marked_fn_inverse_jacobian_of_cuffs {g n : ℕ} (s : Shape)
    (e : (I(g, n) ⊕ I(g, n)) ≃ Fin 2 × Fin s.numNodes)
    (G : Flat(s) ≃L[ℝ] FNCoordinateSpace g n) (V : I(g, n) → Flat(s)) (ε : I(g, n) → ℝ)
    (hV : ∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0, Pi.single i 1))
    (hPair : ∀ i v,
      (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
        -ε i * (G v).1 i) :
    let J : Matrix (I(g, n) ⊕ I(g, n)) (I(g, n) ⊕ I(g, n)) ℝ :=
      fun a b => G.symm (actualMarkedFNUnitColumn b) (e a)
    |J.det| = ((2 : ℝ)^s.numNodes)⁻¹ := by
  intro J
  let v := actual_marked_fn_inverse_logs s G
  have hJ : J = (actualOriginLogRatioVariationMatrix v).submatrix e id := by
    ext a b
    exact (actual_marked_fn_inverse_logs_column s G (e a) b).symm
  obtain ⟨hσ,hL,hT⟩ := actual_marked_fn_inverse_logs_contractions s G V ε hV hPair
  rw [hJ]
  simpa only [Fintype.card_fin] using
    actual_origin_fn_log_ratio_forward_jacobian e v ε hσ hL hT

set_option maxHeartbeats 1000000 in
-- The chart's kernel uses both exact original volume slots and each physical cuff contraction.
/-- In an injective measurable piece of original marked coordinates,
the exact signed original cuff contracts determine the marked WP measure. -/
theorem actual_finite_wp_marked_fn_chart_pushforward_of_cuffs {R : CofiniteSurfaceGroup}
    {g n : ℕ} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    (F : ClassicalFNCoordinates D)
    (s : Shape) (e : (I(g, n) ⊕ I(g, n)) ≃ Fin 2 × Fin s.numNodes)
    (U : Set (FNFlat(g, n))) (hU : MeasurableSet U)
    (hPositive : ∀ x ∈ U, ∀ j, 0 < x (.inl j))
    (f : FNFlat(g, n) → FNFlat(g, n)) (hf : Measurable f) (hinj : InjOn f U)
    (A : FNFlat(g, n) → (FNFlat(g, n) →L[ℝ] FNFlat(g, n)))
    (hA : ∀ x ∈ U, HasFDerivWithinAt f (A x) U x)
    (G : FNFlat(g, n) → (Flat(s) ≃L[ℝ] FNCoordinateSpace g n))
    (hColumn : ∀ x ∈ U, ∀ a b : I(g, n) ⊕ I(g, n),
      A x (Pi.single b 1) a = (G x).symm (actualMarkedFNUnitColumn b) (e a))
    (V : FNFlat(g, n) → I(g, n) → Flat(s)) (ε : FNFlat(g, n) → I(g, n) → ℝ)
    (hV : ∀ x ∈ U, ∀ i, (ε x i = 1 ∨ ε x i = -1) ∧ G x (V x i) = (0, Pi.single i 1))
    (hPair : ∀ x ∈ U, ∀ i v,
      (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V x i) v =
        -ε x i * ((G x) v).1 i) :
    ((markedFNMeasure F).restrict (actualOriginMarkedFNFlat F ⁻¹' U)).map
        (f ∘ actualOriginMarkedFNFlat F) =
      (2 : ℝ≥0∞)^s.numNodes • volume.restrict (f '' U) := by
  let v (x : FNFlat(g, n)) := actual_marked_fn_inverse_logs s (G x)
  have hContractions (x : FNFlat(g, n)) (hx : x ∈ U) :=
    actual_marked_fn_inverse_logs_contractions s (G x) (V x) (ε x) (hV x hx) (hPair x hx)
  simpa only [Fintype.card_fin] using actual_origin_marked_fn_log_ratio_chart_pushforward
    F e U hU hPositive f hf hinj A hA v
    (fun x hx a b => (hColumn x hx a b).trans
      (actual_marked_fn_inverse_logs_column s (G x) (e a) b).symm)
    ε (fun x hx => (hContractions x hx).1) (fun x hx => (hContractions x hx).2.1)
    (fun x hx => (hContractions x hx).2.2)

end WP.V5.Brownian.BC.FiniteForestGeometry
