import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.CapPairs
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.NestedLaw
import Papers.WP.Proof.Geometry.SimplePairMoments.Diagonal
import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Mean

/-! Finite nonnegative pair weights and actual nested-count domination.
The bound is pointwise on the original primitive catalogues. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

theorem selectedSum_ofReal_nonnegative (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (p : Pair H X L → Prop) (F : (Fin 2 → ℝ) → ℝ) (hF : ∀ x, 0 ≤ F x) :
    selectedSum H X L p (fun x => ENNReal.ofReal (F x)) =
      ENNReal.ofReal (selectedSum H X L p F) := by
  classical
  unfold selectedSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by
    split_ifs
    · exact hF _
    · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem typed_product_ofReal (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ)
    (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) :
    ENNReal.ofReal (typeSum H X k L f*typeSum H X l L f) =
      typeSum H X k L (fun t => ENNReal.ofReal (f t))*
        typeSum H X l L (fun t => ENNReal.ofReal (f t)) := by
  unfold typeSum
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg (fun _ _ => hf0 _))]
  congr 1 <;> exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => hf0 _)

theorem nested_weight_le_count (X : G.Moduli g n (fun _ => 0)) (k l : ℕ)
    (L : ℝ) (f : ℝ → ℝ) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    generalPlanarRemainderWindowSum T g n 2 ![k, l]
      (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0) * f (R 1)))) X ≤
      ENNReal.ofReal (C^2)*generalPlanarRemainderWindowSum T g n 2 ![k, l]
        (pantsWindowTest (fun _ => Icc (0 : ℝ) L)) X := by
  classical
  unfold generalPlanarRemainderWindowSum MulticurveTopology.orbitSum
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro o
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro γ
  let x : Fin 2 → ℝ := fun i => H.length (γ.val i)
  have hx0 : ∀ i, 0 ≤ x i := fun i => (H.length_pos _).le
  change pairLengthTest L (fun R => ENNReal.ofReal (f (R 0) * f (R 1))) x ≤
    ENNReal.ofReal (C^2)*pantsWindowTest (fun _ => Icc (0 : ℝ) L) x
  by_cases hx : ∀ i, x i ≤ L
  · have hmem : ∀ i, x i ∈ Icc (0 : ℝ) L := fun i => ⟨hx0 i,hx i⟩
    simp only [pairLengthTest,ite_eq_left hx,pantsWindowTest,ite_eq_left hmem,mul_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_abs_self _).trans
    rw [abs_mul,pow_two]
    exact mul_le_mul (hbound _ (hmem 0)) (hbound _ (hmem 1)) (abs_nonneg _)
      ((abs_nonneg _).trans (hbound _ (hmem 0)))
  · simp only [pairLengthTest,ite_eq_right hx]
    exact bot_le

theorem typed_product_real_upper (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (k l : ℕ) (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C)
    (hs : generalPlanarStarWindowSum T g n 2 ![k, l]
      (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0) * f (R 1)))) X ≠ ⊤)
    (hr : generalPlanarRemainderWindowSum T g n 2 ![k, l]
      (pantsWindowTest (fun _ => Icc (0 : ℝ) L)) X ≠ ⊤) :
    typeSum H X k L f*typeSum H X l L f ≤
      diagonalWeightSum H X L f f +
      (generalPlanarStarWindowSum T g n 2 ![k, l]
        (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0) * f (R 1)))) X).toReal +
      C^2*(generalPlanarRemainderWindowSum T g n 2 ![k, l]
        (pantsWindowTest (fun _ => Icc (0 : ℝ) L)) X).toReal +
      selectedSum H X L (Nondisjoint H T) (fun x => f (x 0)*f (x 1)) := by
  have he := typed_product_upper H T hg X L k l (fun t => ENNReal.ofReal (f t))
  have hprod : (fun x : Fin 2 → ℝ => ENNReal.ofReal (f (x 0))*
      ENNReal.ofReal (f (x 1))) = fun x => ENNReal.ofReal (f (x 0)*f (x 1)) :=
    funext (fun x => (ENNReal.ofReal_mul (hf0 _)).symm)
  rw [hprod,←typed_product_ofReal H X L k l f hf0,
    selectedSum_ofReal_nonnegative H X L _ _ (fun x => mul_nonneg (hf0 _) (hf0 _)),
    selectedSum_ofReal_nonnegative H X L _ _ (fun x => mul_nonneg (hf0 _) (hf0 _))] at he
  have hle := he.trans (add_le_add (add_le_add le_rfl
    (add_le_add le_rfl (nested_weight_le_count H T X k l L f C hbound))) le_rfl)
  have hnt : ENNReal.ofReal (diagonalWeightSum H X L f f) +
      (generalPlanarStarWindowSum T g n 2 ![k, l]
        (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0) * f (R 1)))) X +
      ENNReal.ofReal (C^2)*generalPlanarRemainderWindowSum T g n 2 ![k, l]
        (pantsWindowTest (fun _ => Icc (0 : ℝ) L)) X) +
      ENNReal.ofReal (selectedSum H X L (Nondisjoint H T)
        (fun x => f (x 0)*f (x 1))) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.add_ne_top.mpr ⟨hs,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr⟩⟩,
      ENNReal.ofReal_ne_top⟩
  have ht := ENNReal.toReal_mono hnt hle
  have hp : 0 ≤ typeSum H X k L f*typeSum H X l L f := by
    unfold typeSum
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => hf0 _))
      (Finset.sum_nonneg (fun _ _ => hf0 _))
  rw [ENNReal.toReal_ofReal hp,ENNReal.toReal_add
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.add_ne_top.mpr
      ⟨hs,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr⟩⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hs,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr⟩),
    ENNReal.toReal_add hs (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg C),
    ENNReal.toReal_ofReal (diagonalWeightSum_self_nonneg H X L f),
    ENNReal.toReal_ofReal (by
      unfold selectedSum
      exact Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (hf0 _) (hf0 _)
        · exact le_rfl))] at ht
  exact ht.trans_eq (by ring)

end WP.V5.DenseSimple
