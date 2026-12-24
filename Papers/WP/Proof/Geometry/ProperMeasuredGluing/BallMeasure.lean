import Papers.WP.Proof.Geometry.ProperMeasuredGluing.CompactImages

noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGluing

 theorem ballMap_measure_image {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (mu : Measure X) (nu : Measure Y) (x0 : X) (y0 : Y) (r : ℝ≥0)
    (e : closedBall x0 (r : ℝ) ≃ᵢ closedBall y0 (r : ℝ))
    (hm : (mu.comap (Subtype.val : closedBall x0 (r : ℝ) → X)).map e =
      nu.comap (Subtype.val : closedBall y0 (r : ℝ) → Y))
    (K : Set X) (hK : K ⊆ closedBall x0 (r : ℝ)) :
    mu K = nu (ballMap x0 y0 r e '' K) := by
  let A : Set (closedBall x0 (r : ℝ)) := Subtype.val ⁻¹' K
  have hA : (Subtype.val : closedBall x0 (r : ℝ) → X) '' A = K := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x,hK hx⟩,hx,rfl⟩
  have hei : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have himage : (Subtype.val : closedBall y0 (r : ℝ) → Y) '' (e '' A) =
      ballMap x0 y0 r e '' K := by
    ext y
    constructor
    · rintro ⟨b,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨a.val,ha,ballMap_apply x0 y0 r e a.val a.property⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨e ⟨x,hK hx⟩,⟨⟨x,hK hx⟩,hx,rfl⟩,?_⟩
      exact (ballMap_apply x0 y0 r e x (hK hx)).symm
  calc
    mu K = (mu.comap (Subtype.val : closedBall x0 (r : ℝ) → X)) A := by
      rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet, hA]
    _ = ((mu.comap (Subtype.val : closedBall x0 (r : ℝ) → X)).map e) (e '' A) := by
      rw [hei.map_apply, preimage_image_eq A e.injective]
    _ = (nu.comap (Subtype.val : closedBall y0 (r : ℝ) → Y)) (e '' A) := by rw [hm]
    _ = nu ((Subtype.val : closedBall y0 (r : ℝ) → Y) '' (e '' A)) :=
      comap_subtype_coe_apply isClosed_closedBall.measurableSet _ _
    _ = _ := congrArg nu himage

 theorem eventually_compact_subset_growing_ball {X : Type} [MetricSpace X]
    (x0 : X) (r : ℕ → ℝ≥0) (hr : ∀ n : ℕ, (n : ℝ) ≤ (r n : ℝ))
    (K : Set X) (hK : IsCompact K) :
    ∀ᶠ n in atTop, K ⊆ closedBall x0 (r n : ℝ) := by
  obtain ⟨b,hb⟩ := hK.isBounded.subset_closedBall x0
  obtain ⟨N,hN⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  exact (hb hx).trans (hN.trans ((by exact_mod_cast hn : (N : ℝ) ≤ n).trans (hr n)))

/-- Full normal finite-on-compacts measure inequality from the actual
cofinal measured ball maps. It uses outer regularity rather than a DCT for
an arbitrary ultrafilter. -/
theorem compact_measure_le_limit_image {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (mu : Measure X) (nu : Measure Y) [Measure.OuterRegular nu]
    (x0 : X) (y0 : Y) (r : ℕ → ℝ≥0) (hr : ∀ n : ℕ, (n : ℝ) ≤ (r n : ℝ))
    (e : ∀ n, closedBall x0 (r n : ℝ) ≃ᵢ closedBall y0 (r n : ℝ))
    (hm : ∀ n, (mu.comap (Subtype.val : closedBall x0 (r n : ℝ) → X)).map (e n) =
      nu.comap (Subtype.val : closedBall y0 (r n : ℝ) → Y))
    (L : Filter ℕ) [L.NeBot] (hL : L ≤ atTop) (f : X → Y)
    (hf : ∀ x, Tendsto (fun n => ballMap x0 y0 (r n) (e n) x) L (𝓝 (f x)))
    (K : Set X) (hK : IsCompact K) : mu K ≤ nu (f '' K) := by
  rw [(f '' K).measure_eq_iInf_isOpen nu]
  refine le_iInf fun V => le_iInf fun hKV => le_iInf fun hV => ?_
  have hsub : ∀ᶠ n in L, K ⊆ closedBall x0 (r n : ℝ) :=
    (eventually_compact_subset_growing_ball x0 r hr K hK).filter_mono hL
  have hi : ∀ᶠ n in L, Isometry (fun x : K => ballMap x0 y0 (r n) (e n) x.val) := by
    filter_upwards [hsub] with n hn
    exact Isometry.of_dist_eq fun a b => ballMap_dist x0 y0 (r n) (e n) a.val b.val
      (hn a.property) (hn b.property)
  have hiV := eventually_image_subset_of_isometries K hK
    (fun n => ballMap x0 y0 (r n) (e n)) f (fun x _ => hf x) hi V hV hKV
  obtain ⟨n,hn,hnV⟩ := (hsub.and hiV).exists
  calc
    mu K = nu (ballMap x0 y0 (r n) (e n) '' K) := ballMap_measure_image mu nu x0 y0 (r n) (e n) (hm n) K hn
    _ ≤ nu V := measure_mono hnV

end WP.V5.MeasuredGeometry.ProperGluing
