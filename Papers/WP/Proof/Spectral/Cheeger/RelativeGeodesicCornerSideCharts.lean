import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCornerSmoothing

/-! Side selection at an embedded local graph and the corresponding
transverse two-half-plane corner equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric _root_.Topology
open scoped NNReal

private def verticalGraphShift {g : ℝ → ℝ} (hg : Continuous g) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 + g p.1)
  invFun p := (p.1, p.2 - g p.1)
  left_inv p := Prod.ext rfl (by dsimp; ring)
  right_inv p := Prod.ext rfl (by dsimp; ring)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

private theorem cornerSide_false_eq_preimage {g : ℝ → ℝ} (hg : Continuous g) :
    cornerSide false g = (verticalGraphShift hg).symm ⁻¹' (univ ×ˢ Iio 0) := by
  ext p
  change p.2 < g p.1 ↔ p.1 ∈ (univ : Set ℝ) ∧ p.2 - g p.1 < 0
  simp only [mem_univ, true_and, sub_neg]

private theorem cornerSide_true_eq_preimage {g : ℝ → ℝ} (hg : Continuous g) :
    cornerSide true g = (verticalGraphShift hg).symm ⁻¹' (univ ×ˢ Ioi 0) := by
  ext p
  change g p.1 < p.2 ↔ p.1 ∈ (univ : Set ℝ) ∧ 0 < p.2 - g p.1
  simp only [mem_univ, true_and, sub_pos]

/-- Either strict side of a continuous graph is regular open. -/
theorem cornerSide_regularOpen {g : ℝ → ℝ} (hg : Continuous g) (above : Bool) :
    interior (closure (cornerSide above g)) = cornerSide above g := by
  let e := (verticalGraphShift hg).symm
  cases above
  · rw [cornerSide_false_eq_preimage hg,
      ← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous,
      ← e.isOpenMap.preimage_interior_eq_interior_preimage e.continuous,
      closure_prod_eq, closure_univ, closure_Iio, interior_prod_eq, interior_univ, interior_Iic]
  · rw [cornerSide_true_eq_preimage hg,
      ← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous,
      ← e.isOpenMap.preimage_interior_eq_interior_preimage e.continuous,
      closure_prod_eq, closure_univ, closure_Ioi, interior_prod_eq, interior_univ, interior_Ici]

/-- Both strict sides have exactly the graph as their frontier. -/
theorem cornerSide_frontier_eq_graph {g : ℝ → ℝ} (hg : Continuous g) (above : Bool) :
    frontier (cornerSide above g) = {p | p.2 = g p.1} := by
  let e := (verticalGraphShift hg).symm
  cases above
  · rw [cornerSide_false_eq_preimage hg,
      ← e.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous]
    ext p
    change (e p ∈ frontier ((univ : Set ℝ) ×ˢ Iio 0)) ↔ p.2 = g p.1
    rw [frontier, closure_prod_eq, closure_univ, closure_Iio,
      interior_prod_eq, interior_univ, interior_Iio]
    change ((True ∧ p.2 - g p.1 ≤ 0) ∧ ¬ (True ∧ p.2 - g p.1 < 0)) ↔ p.2 = g p.1
    simp only [true_and, not_lt]
    constructor
    · intro h
      linarith [h.1, h.2]
    · intro h
      simp [h]
  · rw [cornerSide_true_eq_preimage hg,
      ← e.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous]
    ext p
    change (e p ∈ frontier ((univ : Set ℝ) ×ˢ Ioi 0)) ↔ p.2 = g p.1
    rw [frontier, closure_prod_eq, closure_univ, closure_Ioi,
      interior_prod_eq, interior_univ, interior_Ioi]
    change ((True ∧ 0 ≤ p.2 - g p.1) ∧ ¬ (True ∧ 0 < p.2 - g p.1)) ↔ p.2 = g p.1
    simp only [true_and, not_lt]
    constructor
    · intro h
      linarith [h.1, h.2]
    · intro h
      simp [h]

/-- A regular-open side with one graph as its entire boundary in an open
chart is one of the two strict sides. -/
theorem regularOpen_eq_one_side_of_graph {g : ℝ → ℝ} (hg : Continuous g)
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hF : frontier D = {p | p.2 = g p.1}) :
    D = cornerSide true g ∨ D = cornerSide false g := by
  let e := verticalGraphShift hg
  let A := cornerSide true g
  let B := cornerSide false g
  have hPre {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) : IsPreconnected (e.symm ⁻¹' S) := by
    rw [show e.symm ⁻¹' S = e '' S from (e.image_eq_preimage_symm S).symm]
    exact hS.image e e.continuous.continuousOn
  have hA : IsPreconnected A := by
    rw [show A = e.symm ⁻¹' (univ ×ˢ Ioi 0) from cornerSide_true_eq_preimage hg]
    exact hPre (isPreconnected_univ.prod isPreconnected_Ioi)
  have hB : IsPreconnected B := by
    rw [show B = e.symm ⁻¹' (univ ×ˢ Iio 0) from cornerSide_false_eq_preimage hg]
    exact hPre (isPreconnected_univ.prod isPreconnected_Iio)
  have hDecide {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
      (hNot : Disjoint S (frontier D)) : S ⊆ D ∨ S ⊆ (closure D)ᶜ := by
    apply hS.subset_or_subset hD isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.mpr subset_closure)
    intro p hp
    by_cases hCl : p ∈ closure D
    · apply Or.inl
      by_contra hMissing
      apply Set.disjoint_left.mp hNot hp
      exact ⟨hCl, hD.interior_eq.symm ▸ hMissing⟩
    · exact Or.inr hCl
  have hA' : Disjoint A (frontier D) := by
    rw [hF]
    exact Set.disjoint_left.mpr fun p (hp : g p.1 < p.2) (he : p.2 = g p.1) => hp.ne' he
  have hB' : Disjoint B (frontier D) := by
    rw [hF]
    exact Set.disjoint_left.mpr fun p (hp : p.2 < g p.1) (he : p.2 = g p.1) => hp.ne he
  have hGraph (p : ℝ × ℝ) (hp : p.2 = g p.1) : p ∈ frontier D := by
    rw [hF]
    exact hp
  have hPoint : (0, g 0) ∈ frontier D := hGraph _ rfl
  have hNoD {p : ℝ × ℝ} (hp : p ∈ D) (he : p.2 = g p.1) : False :=
    (hGraph p he).2 (hD.interior_eq.symm ▸ hp)
  rcases hDecide hA hA' with hAd | hAd <;> rcases hDecide hB hB' with hBd | hBd
  · have hCl : closure D = univ := eq_univ_of_forall fun p => by
      rcases lt_trichotomy (g p.1) p.2 with hp | hp | hp
      · exact subset_closure (hAd hp)
      · exact (hGraph p hp.symm).1
      · exact subset_closure (hBd hp)
    have hAll : D = univ := by rw [← hReg, hCl, interior_univ]
    simp [hAll] at hPoint
  · left
    refine Subset.antisymm ?_ hAd
    intro p hp
    change g p.1 < p.2
    rcases lt_trichotomy (g p.1) p.2 with h | h | h
    · exact h
    · exact False.elim (hNoD hp h.symm)
    · exact False.elim (hBd h (subset_closure hp))
  · right
    refine Subset.antisymm ?_ hBd
    intro p hp
    change p.2 < g p.1
    rcases lt_trichotomy (g p.1) p.2 with h | h | h
    · exact False.elim (hAd h (subset_closure hp))
    · exact False.elim (hNoD hp h.symm)
    · exact h
  · have hEmpty : D = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      rcases lt_trichotomy (g p.1) p.2 with h | h | h
      · exact hAd h (subset_closure hp)
      · exact hNoD hp h.symm
      · exact hBd h (subset_closure hp)
    simp [hEmpty] at hPoint

/-- The intersection of the strict positive half-planes is the upper
corner after the linear change to difference and sum coordinates. -/
theorem mem_cornerSide_true_abs_iff {a b : ℝ} :
    (a - b, a + b) ∈ cornerSide true abs ↔ 0 < a ∧ 0 < b := by
  change |a - b| < a + b ↔ 0 < a ∧ 0 < b
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The union of the strict negative half-planes is the lower corner
after the same linear change. -/
theorem mem_cornerSide_false_abs_iff {a b : ℝ} :
    (a - b, a + b) ∈ cornerSide false abs ↔ a < 0 ∨ b < 0 := by
  change a + b < |a - b| ↔ a < 0 ∨ b < 0
  rw [abs_eq_max_neg, lt_max_iff]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

private def cornerCoordinates (r : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (σ : ℝ) (hσ : σ * σ = 1) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p :=
    let a := (p.2 + p.1) / 2
    let b := (p.2 - p.1) / 2
    (r + a, g (r + a) + σ * b)
  invFun p :=
    let a := p.1 - r
    let b := σ * (p.2 - g p.1)
    (a - b, a + b)
  left_inv p := by
    have hb : σ * (g (r + (p.2 + p.1) / 2) + σ * ((p.2 - p.1) / 2)
        - g (r + (p.2 + p.1) / 2)) = (p.2 - p.1) / 2 := by
      rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    apply Prod.ext <;> dsimp <;> rw [hb] <;> ring
  right_inv p := by
    have ha : r + (p.1 - r + σ * (p.2 - g p.1) +
        (p.1 - r - σ * (p.2 - g p.1))) / 2 = p.1 := by ring
    apply Prod.ext
    · exact ha
    · dsimp
      rw [ha, show (p.1 - r + σ * (p.2 - g p.1) -
        (p.1 - r - σ * (p.2 - g p.1))) / 2 = σ * (p.2 - g p.1) by ring,
        ← mul_assoc, hσ, one_mul]
      ring
  continuous_toFun := by
    have ha : Continuous (fun p : ℝ × ℝ => r + (p.2 + p.1) / 2) :=
      continuous_const.add ((continuous_snd.add continuous_fst).div_const _)
    have hb : Continuous (fun p : ℝ × ℝ => σ * ((p.2 - p.1) / 2)) :=
      continuous_const.mul ((continuous_snd.sub continuous_fst).div_const _)
    exact ha.prodMk ((hg.comp ha).add hb)
  continuous_invFun := by
    have ha : Continuous (fun p : ℝ × ℝ => p.1 - r) := continuous_fst.sub continuous_const
    have hb : Continuous (fun p : ℝ × ℝ => σ * (p.2 - g p.1)) :=
      continuous_const.mul (continuous_snd.sub (hg.comp continuous_fst))
    exact (ha.sub hb).prodMk (ha.add hb)

/-- A chart with an interface graph and a transverse vertical strip seam can
be put into the corner coordinates used for finite smoothing. The chart
still covers the same physical neighborhood. -/
theorem exists_corner_chart_of_graph_and_strip_with_coordinates {X : Type*} [TopologicalSpace X]
    {D V : Set X} {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) (above fill : Bool)
    (chart : ℝ × ℝ → X) (hChart : IsOpenEmbedding chart)
    (hD : chart ⁻¹' D = cornerSide above g) (hV : chart ⁻¹' V = {p | p.1 < r}) :
    ∃ e : ℝ × ℝ → X, IsOpenEmbedding e ∧ range e = range chart ∧ e (0, 0) = chart (r, g r) ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ q,
        e q = chart (r + (q.2 + q.1) / 2,
          g (r + (q.2 + q.1) / 2) + σ * ((q.2 - q.1) / 2)) := by
  let σ : ℝ := if above = !fill then 1 else -1
  have hσ : σ * σ = 1 := by dsimp [σ]; split <;> norm_num
  let T := cornerCoordinates r hg σ hσ
  refine ⟨chart ∘ T, hChart.comp T.isOpenEmbedding, T.surjective.range_comp chart, ?_, ?_,
    ⟨σ, ?_, fun _ => rfl⟩⟩
  rotate_left 2
  · dsimp [σ]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change chart (T (0, 0)) = chart (r, g r)
    congr 1
    exact Prod.ext (by change r + ((0 : ℝ) + 0) / 2 = r; ring)
      (by change g (r + ((0 : ℝ) + 0) / 2) + σ * ((0 - 0) / 2) = g r; simp)
  · have hClV : chart ⁻¹' closure V = {p | p.1 ≤ r} := by
      rw [hChart.isOpenMap.preimage_closure_eq_closure_preimage hChart.continuous, hV,
        show {p : ℝ × ℝ | p.1 < r} = Iio r ×ˢ univ from
          Set.ext fun p => by simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_Iio],
        closure_prod_eq, closure_Iio, closure_univ]
      exact Set.ext fun p => by simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, mem_Iic]
    ext p
    let a := (p.2 + p.1) / 2
    let b := (p.2 - p.1) / 2
    have hp : (a - b, a + b) = p := Prod.ext (by dsimp [a, b]; ring)
      (by dsimp [a, b]; ring)
    have hPlus := mem_cornerSide_true_abs_iff (a := a) (b := b)
    have hMinus := mem_cornerSide_false_abs_iff (a := a) (b := b)
    rw [hp] at hPlus hMinus
    have hTd : T p ∈ chart ⁻¹' D ↔ T p ∈ cornerSide above g := by rw [hD]
    have hTv : T p ∈ chart ⁻¹' V ↔ r + a < r := by rw [hV]; rfl
    have hTcl : T p ∈ chart ⁻¹' closure V ↔ r + a ≤ r := by rw [hClV]; rfl
    cases fill
    · change (T p ∈ chart ⁻¹' D ∧ T p ∉ chart ⁻¹' closure V) ↔ p ∈ cornerSide true abs
      have ha : ¬ r + a ≤ r ↔ 0 < a := by
        rw [not_le]
        constructor <;> intro h <;> linarith
      have hb : T p ∈ cornerSide above g ↔ 0 < b := by
        cases above
        · change g (r + a) + (if false = !false then 1 else -1) * b < g (r + a) ↔ 0 < b
          norm_num
        · change g (r + a) < g (r + a) + (if true = !false then 1 else -1) * b ↔ 0 < b
          norm_num
      rw [hTd, hTcl, hPlus, ha, hb, and_comm]
    · change (T p ∈ chart ⁻¹' D ∨ T p ∈ chart ⁻¹' V) ↔ p ∈ cornerSide false abs
      have ha : r + a < r ↔ a < 0 := by
        constructor <;> intro h <;> linarith
      have hb : T p ∈ cornerSide above g ↔ b < 0 := by
        cases above
        · change g (r + a) + (if false = !true then 1 else -1) * b < g (r + a) ↔ b < 0
          norm_num
        · change g (r + a) < g (r + a) + (if true = !true then 1 else -1) * b ↔ b < 0
          norm_num
      rw [hTd, hTv, hMinus, ha, hb, or_comm]

/-- A chart with an interface graph and a transverse vertical strip seam can
be put into the corner coordinates used for finite smoothing. The chart
still covers the same physical neighborhood. -/
theorem exists_corner_chart_of_graph_and_strip {X : Type*} [TopologicalSpace X]
    {D V : Set X} {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) (above fill : Bool)
    (chart : ℝ × ℝ → X) (hChart : IsOpenEmbedding chart)
    (hD : chart ⁻¹' D = cornerSide above g) (hV : chart ⁻¹' V = {p | p.1 < r}) :
    ∃ e : ℝ × ℝ → X, IsOpenEmbedding e ∧ range e = range chart ∧ e (0, 0) = chart (r, g r) ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs := by
  obtain ⟨e, he, hrange, horigin, hshape, _⟩ :=
    exists_corner_chart_of_graph_and_strip_with_coordinates hg r above fill chart hChart hD hV
  exact ⟨e, he, hrange, horigin, hshape⟩

/-- The linear sum and difference change for two flat transverse
interfaces preserves the unit box and its Lipschitz cost. -/
theorem exists_corner_chart_of_flat_graph_and_strip_lipschitz {X : Type*} [MetricSpace X]
    {D V : Set X} (above fill : Bool) (chart : ℝ × ℝ → X)
    (hChart : IsOpenEmbedding chart) (hD : chart ⁻¹' D = cornerSide above (fun _ => 0))
    (hV : chart ⁻¹' V = {p | p.1 < 0}) {K : ℝ≥0}
    (hLip : LipschitzOnWith K chart (Icc (-1) 1 ×ˢ Icc (-1) 1)) :
    ∃ e : ℝ × ℝ → X, IsOpenEmbedding e ∧ range e = range chart ∧
      e (0, 0) = chart (0, 0) ∧
      e ⁻¹' (if fill then D ∪ V else D \ closure V) = cornerSide (!fill) abs ∧
      LipschitzOnWith K e (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨e, he, hRange, hPoint, hShape, σ, hσ, hCoords⟩ :=
    exists_corner_chart_of_graph_and_strip_with_coordinates
      (g := fun _ => 0) continuous_const 0 above fill chart hChart hD hV
  let T (p : ℝ × ℝ) := ((p.2 + p.1) / 2, σ * ((p.2 - p.1) / 2))
  have hT0 : T (0, 0) = (0, 0) := by simp [T]
  have hTe : e = chart ∘ T := by
    funext q
    simpa only [T, Function.comp_apply, zero_add] using hCoords q
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hT : LipschitzWith 1 T := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h₁ : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact le_max_left _ _
    have h₂ : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, ← Real.dist_eq]
      exact le_max_right _ _
    obtain ⟨h₁a, h₁b⟩ := abs_le.mp h₁
    obtain ⟨h₂a, h₂b⟩ := abs_le.mp h₂
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    change |(p.2 + p.1) / 2 - (q.2 + q.1) / 2| ≤ dist p q ∧
      |σ * ((p.2 - p.1) / 2) - σ * ((q.2 - q.1) / 2)| ≤ dist p q
    rw [← mul_sub, abs_mul, hσabs, one_mul]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hBox : (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) = closedBall (0, 0) 1 := by
    ext p
    change (p.1 ∈ Icc (-1) 1 ∧ p.2 ∈ Icc (-1) 1) ↔ dist p (0, 0) ≤ 1
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_le, mem_Icc]
  have hMap : MapsTo T (Icc (-1) 1 ×ˢ Icc (-1) 1) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [hBox]
    intro p hp
    change dist (T p) (0, 0) ≤ 1
    rw [← hT0]
    exact (by simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul p (0, 0) :
      dist (T p) (T (0, 0)) ≤ dist p (0, 0)).trans hp
  refine ⟨e, he, hRange, hPoint, hShape, ?_⟩
  rw [hTe]
  simpa only [mul_one] using hLip.comp hT.lipschitzOnWith hMap

/-- The corner equation is unchanged by regularizing the original side. -/
theorem cornerSide_preimage_regularize {X : Type*} [TopologicalSpace X]
    {D : Set X} {g : ℝ → ℝ} (hg : Continuous g) {above : Bool}
    {chart : ℝ × ℝ → X} (hc : IsOpenEmbedding chart)
    (hEq : chart ⁻¹' D = cornerSide above g) :
    chart ⁻¹' interior (closure D) = cornerSide above g := by
  rw [hc.isOpenMap.preimage_interior_eq_interior_preimage hc.continuous,
    hc.isOpenMap.preimage_closure_eq_closure_preimage hc.continuous, hEq]
  exact cornerSide_regularOpen hg above

end WP.Spectral.RelativeGeodesic
