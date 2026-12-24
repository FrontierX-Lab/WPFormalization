import Papers.WP.Proof.Geometry.ProperMeasuredGluing.BallMaps
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Metric Filter
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGluing

 theorem eventually_mem_growing_ball {X : Type} [MetricSpace X]
    (x0 : X) (r : ℕ → ℝ≥0) (hr : ∀ n : ℕ, (n : ℝ) ≤ (r n : ℝ)) (x : X) :
    ∀ᶠ n in atTop, x ∈ closedBall x0 (r n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (dist x x0)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans ((by exact_mod_cast hn : (N : ℝ) ≤ n).trans (hr n))

private theorem limit_inverse {X Y I : Type} [MetricSpace X] [MetricSpace Y]
    {L : Filter I} [L.NeBot] (F : I → X → Y) (G : I → Y → X)
    (f : X → Y) (g : Y → X)
    (hf : ∀ x, Tendsto (fun n => F n x) L (𝓝 (f x)))
    (hg : ∀ y, Tendsto (fun n => G n y) L (𝓝 (g y)))
    (herror : ∀ y, ∀ᶠ n in L,
      dist (F n (g y)) (F n (G n y)) ≤ dist (g y) (G n y))
    (hinv : ∀ y, ∀ᶠ n in L, F n (G n y) = y) : Function.LeftInverse f g := by
  intro y
  have ht : Tendsto (fun n => dist (f (g y)) (F n (g y)) + dist (g y) (G n y)) L (𝓝 0) := by
    have ha := (tendsto_const_nhds : Tendsto (fun _ : I => f (g y)) L (𝓝 (f (g y)))).dist (hf (g y))
    have hb := (tendsto_const_nhds : Tendsto (fun _ : I => g y) L (𝓝 (g y))).dist (hg y)
    simpa only [dist_self, zero_add] using ha.add hb
  have hle : ∀ᶠ n in L, dist (f (g y)) y ≤
      dist (f (g y)) (F n (g y)) + dist (g y) (G n y) := by
    filter_upwards [herror y, hinv y] with n hn hi
    calc
      dist (f (g y)) y = dist (f (g y)) (F n (G n y)) := congrArg (dist (f (g y))) hi.symm
      _ ≤ dist (f (g y)) (F n (g y)) + dist (F n (g y)) (F n (G n y)) := dist_triangle _ _ _
      _ ≤ _ := add_le_add le_rfl hn
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht hle)

/-- Actual pointed isometry, built by a common compact limit of the two
original ball maps. Separate ball choices need not be compatible. The limit
filter and its pointwise convergence are explicit for subsequent measure work. -/
theorem growing_pointed_ball_isometries_glue {X Y : Type}
    [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    (x0 : X) (y0 : Y) (r : ℕ → ℝ≥0) (hr : ∀ n : ℕ, (n : ℝ) ≤ (r n : ℝ))
    (e : ∀ n, closedBall x0 (r n : ℝ) ≃ᵢ closedBall y0 (r n : ℝ))
    (he : ∀ n, e n ⟨x0,mem_closedBall_self (r n).property⟩ =
      ⟨y0,mem_closedBall_self (r n).property⟩) :
    ∃ E : X ≃ᵢ Y, E x0 = y0 ∧
      (∀ x, Tendsto (fun n => ballMap x0 y0 (r n) (e n) x)
        (Ultrafilter.of (atTop : Filter ℕ)).toFilter (𝓝 (E x))) ∧
      (∀ y, Tendsto (fun n => ballMap y0 x0 (r n) (e n).symm y)
        (Ultrafilter.of (atTop : Filter ℕ)).toFilter (𝓝 (E.symm y))) := by
  let F := fun n => ballMap x0 y0 (r n) (e n)
  let G := fun n => ballMap y0 x0 (r n) (e n).symm
  have he' (n) : (e n).symm ⟨y0,mem_closedBall_self (r n).property⟩ =
      ⟨x0,mem_closedBall_self (r n).property⟩ := by
    rw [← he n, (e n).symm_apply_apply]
  let T := (∀ x : X, closedBall y0 (dist x x0)) × (∀ y : Y, closedBall x0 (dist y y0))
  let P : ℕ → T := fun n =>
    (fun x => ⟨F n x, ballMap_bound x0 y0 (r n) (e n) (he n) x⟩,
     fun y => ⟨G n y, ballMap_bound y0 x0 (r n) (e n).symm (he' n) y⟩)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let p : T := (U.map P).lim
  have hp : Tendsto P (U : Filter ℕ) (𝓝 p) := (U.map P).le_nhds_lim
  let f : X → Y := fun x => (p.1 x).val
  let g : Y → X := fun y => (p.2 y).val
  have hf (x : X) : Tendsto (fun n => F n x) (U : Filter ℕ) (𝓝 (f x)) := by
    have hc : Continuous (fun q : T => (q.1 x).val) :=
      continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    exact (hc.tendsto p).comp hp
  have hg (y : Y) : Tendsto (fun n => G n y) (U : Filter ℕ) (𝓝 (g y)) := by
    have hc : Continuous (fun q : T => (q.2 y).val) :=
      continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
    exact (hc.tendsto p).comp hp
  have hxb (x : X) : ∀ᶠ n in (U : Filter ℕ), x ∈ closedBall x0 (r n : ℝ) :=
    (eventually_mem_growing_ball x0 r hr x).filter_mono (Ultrafilter.of_le atTop)
  have hyb (y : Y) : ∀ᶠ n in (U : Filter ℕ), y ∈ closedBall y0 (r n : ℝ) :=
    (eventually_mem_growing_ball y0 r hr y).filter_mono (Ultrafilter.of_le atTop)
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x x'
    have hEq : (fun n => dist (F n x) (F n x')) =ᶠ[U] (fun _ => dist x x') := by
      filter_upwards [hxb x, hxb x'] with n hn hn'
      exact ballMap_dist x0 y0 (r n) (e n) x x' hn hn'
    exact tendsto_nhds_unique ((hf x).dist (hf x')) ((tendsto_congr' hEq).mpr tendsto_const_nhds)
  have hgf : Function.LeftInverse f g := by
    apply limit_inverse F G f g hf hg
    · intro y
      filter_upwards [hxb (g y), hyb y] with n hn hy
      have hm : G n y ∈ closedBall x0 (r n : ℝ) := by
        dsimp only [G]
        rw [ballMap_apply y0 x0 (r n) (e n).symm y hy]
        exact ((e n).symm ⟨y,hy⟩).property
      exact (ballMap_dist x0 y0 (r n) (e n) (g y) (G n y) hn hm).le
    · intro y
      filter_upwards [hyb y] with n hy
      simpa only [F, G, IsometryEquiv.symm_symm] using
        ballMap_inverse y0 x0 (r n) (e n).symm y hy
  have hfg : Function.LeftInverse g f := by
    apply limit_inverse G F g f hg hf
    · intro x
      filter_upwards [hyb (f x), hxb x] with n hn hx
      have hm : F n x ∈ closedBall y0 (r n : ℝ) := by
        dsimp only [F]
        rw [ballMap_apply x0 y0 (r n) (e n) x hx]
        exact ((e n) ⟨x,hx⟩).property
      exact (ballMap_dist y0 x0 (r n) (e n).symm (f x) (F n x) hn hm).le
    · intro x
      filter_upwards [hxb x] with n hx
      exact ballMap_inverse x0 y0 (r n) (e n) x hx
  let E : X ≃ᵢ Y :=
    { toEquiv := { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf }
      isometry_toFun := hi }
  refine ⟨E, ?_, hf, hg⟩
  have heq : (fun n => F n x0) =ᶠ[U] (fun _ => y0) :=
    Filter.Eventually.of_forall fun n => ballMap_root x0 y0 (r n) (e n) (he n)
  exact tendsto_nhds_unique (hf x0) ((tendsto_congr' heq).mpr tendsto_const_nhds)

end WP.V5.MeasuredGeometry.ProperGluing
