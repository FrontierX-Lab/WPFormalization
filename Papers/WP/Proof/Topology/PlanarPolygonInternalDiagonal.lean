import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Order.IntermediateValue
import Papers.WP.Proof.Topology.PlanarFirstExit
import Vendor.PlanarJordan.Schoenflies.JordanClosed
import Vendor.PlanarJordan.Schoenflies.PolygonBridge
import Vendor.PlanarJordan.Schoenflies.PrePolygonArc
import Vendor.PlanarJordan.Schoenflies.Strip

/-! Internal diagonals of arbitrary simple planar polygons. -/

/-! Ordered graph branches in an open slab bound an entire strip of a
single component, provided no further boundary branch passes between. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Disjoint continuous graph branches have the same vertical order at
every abscissa of a common interval. -/
theorem regular_graph_slab_vertical_order (f g : ℝ → ℝ) {a b x₀ x : ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hDisj : ∀ u ∈ Ioo a b, f u ≠ g u)
    (hx₀ : x₀ ∈ Ioo a b) (hx : x ∈ Ioo a b) : f x₀ < g x₀ ↔ f x < g x := by
  have hImpl {u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (h : f u < g u) :
      f v < g v := by
    by_contra! hv'
    have hIV := (convex_Ioo a b).isPreconnected.intermediate_value hu hv (hf.sub hg)
    obtain ⟨z, hz, heq⟩ := hIV ⟨(sub_neg.mpr h).le, sub_nonneg.mpr hv'⟩
    exact hDisj z hz (sub_eq_zero.mp heq)
  exact ⟨hImpl hx₀ hx, hImpl hx hx₀⟩

private def openGraphStrip (f g : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ f p.1 < p.2 ∧ p.2 < g p.1}

private theorem isPreconnected_openGraphStrip (f g : ℝ → ℝ) {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hOrder : ∀ x ∈ Ioo a b, f x < g x) : IsPreconnected (openGraphStrip f g a b) := by
  let P := Ioo a b ×ˢ Ioo (0 : ℝ) 1
  let F (p : ℝ × ℝ) := (p.1, f p.1 + p.2 * (g p.1 - f p.1))
  have hF : ContinuousOn F P := by
    have hf' : ContinuousOn (f ∘ Prod.fst) P :=
      hf.comp continuous_fst.continuousOn (fun _ h => h.1)
    have hg' : ContinuousOn (g ∘ Prod.fst) P :=
      hg.comp continuous_fst.continuousOn (fun _ h => h.1)
    exact continuous_fst.continuousOn.prodMk (hf'.add (continuous_snd.continuousOn.mul (hg'.sub hf')))
  have hEq : F '' P = openGraphStrip f g a b := by
    ext p
    constructor
    · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
      have hGap := sub_pos.mpr (hOrder x hx)
      exact ⟨hx, by dsimp [F]; nlinarith [mul_pos hs.1 hGap],
        by dsimp [F]; nlinarith [mul_lt_mul_of_pos_right hs.2 hGap]⟩
    · rintro ⟨hx, hlo, hhi⟩
      have hGap := sub_pos.mpr (hOrder p.1 hx)
      let s := (p.2 - f p.1) / (g p.1 - f p.1)
      have hs : s ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (sub_pos.mpr hlo) hGap, (div_lt_iff₀ hGap).mpr ?_⟩
        linarith
      refine ⟨(p.1, s), ⟨hx, hs⟩, Prod.ext rfl ?_⟩
      change f p.1 + s * (g p.1 - f p.1) = p.2
      rw [div_mul_cancel₀ _ hGap.ne']
      ring
  rw [← hEq]
  exact ((convex_Ioo a b).isPreconnected.prod (convex_Ioo (0 : ℝ) 1).isPreconnected).image F hF

/-- A slab strip which avoids the frontier lies wholly on the same side
of that frontier as any one point in the strip. -/
theorem regular_graph_slab_side (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (f g : ℝ → ℝ) {a b : ℝ}
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hOrder : ∀ x ∈ Ioo a b, f x < g x)
    (hNoBoundary : ∀ p : ℝ × ℝ, p.1 ∈ Ioo a b → f p.1 < p.2 → p.2 < g p.1 → p ∉ frontier U)
    {p₀ : ℝ × ℝ} (hx₀ : p₀.1 ∈ Ioo a b) (h₀ : f p₀.1 < p₀.2) (h₁ : p₀.2 < g p₀.1)
    (hInside : p₀ ∈ U) :
    ∀ p : ℝ × ℝ, p.1 ∈ Ioo a b → f p.1 < p.2 → p.2 < g p.1 → p ∈ U := by
  let S := openGraphStrip f g a b
  have hConn : IsPreconnected S := isPreconnected_openGraphStrip f g hf hg hOrder
  have hCover : S ⊆ U ∪ (closure U)ᶜ := by
    intro p hp
    rcases hp with ⟨hx, hlo, hhi⟩
    by_cases hu : p ∈ U
    · exact Or.inl hu
    · right
      intro hClose
      apply hNoBoundary p hx hlo hhi
      rw [hU.frontier_eq]
      exact ⟨hClose, hu⟩
  have hMeet : (S ∩ U).Nonempty := ⟨p₀, ⟨hx₀, h₀, h₁⟩, hInside⟩
  intro p hx hlo hhi
  have hp : p ∈ S := ⟨hx, hlo, hhi⟩
  refine (hCover hp).resolve_right ?_
  intro hOut
  obtain ⟨z, _, hu, hClosed⟩ := hConn U (closure U)ᶜ hU isClosed_closure.isOpen_compl
    hCover hMeet ⟨p, hp, hOut⟩
  exact hClosed (subset_closure hu)

end WP.Spectral.RelativeGeodesic

end

/-! The local inside sector at a normalized extremal polygon corner.
This identifies which side of an edge-free prospective diagonal lies
inside the original polygon. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

private theorem preconnected_avoiding_frontier_side
    {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsPreconnected V) (hNo : Disjoint V (frontier U)) :
    V ⊆ U ∨ Disjoint V U := by
  have hCover : V ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inl h
    · right
      intro h'
      apply disjoint_left.mp hNo hx
      rw [hU.frontier_eq]
      exact ⟨h', h⟩
  have hd : Disjoint U (closure U)ᶜ := disjoint_left.mpr fun _ hu hc => hc (subset_closure hu)
  exact (hV.subset_or_subset hU isClosed_closure.isOpen_compl hd hCover).imp_right fun h =>
    disjoint_left.mpr fun _ hv hu => h hv (subset_closure hu)

/-- In a small box centered at a corner, the interior lies in the
positive quadrant when the two incident positive rays are the whole
local frontier and the negative corner contains an exterior point. -/
theorem normalized_extremal_corner_positive_quadrant_inside
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    (hRoot : (0 : ℝ × ℝ) ∈ frontier U)
    (hBoundary : ∀ x ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
      x ∈ frontier U ↔ (x.1 = 0 ∧ 0 ≤ x.2) ∨ (x.2 = 0 ∧ 0 ≤ x.1))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ Ioo (-ε) 0 ×ˢ Ioo (-ε) 0) (hOuter : x₀ ∉ U) :
    Ioo 0 ε ×ˢ Ioo 0 ε ⊆ U := by
  let N := Ioo (-ε) ε ×ˢ Ioo (-ε) ε
  let left := Ioo (-ε) 0 ×ˢ Ioo (-ε) ε
  let lower := Ioo (-ε) ε ×ˢ Ioo (-ε) 0
  let outer := left ∪ lower
  let corner := Ioo 0 ε ×ˢ Ioo 0 ε
  have hNopen : IsOpen N := isOpen_Ioo.prod isOpen_Ioo
  have hx₀' : x₀ ∈ left ∩ lower :=
    ⟨⟨hx₀.1, ⟨hx₀.2.1, hx₀.2.2.trans hε⟩⟩, ⟨⟨hx₀.1.1, hx₀.1.2.trans hε⟩, hx₀.2⟩⟩
  have hOuterPre : IsPreconnected outer :=
    IsPreconnected.union' ⟨x₀, hx₀'⟩
      ((convex_Ioo (-ε) 0).isPreconnected.prod (convex_Ioo (-ε) ε).isPreconnected)
      ((convex_Ioo (-ε) ε).isPreconnected.prod (convex_Ioo (-ε) 0).isPreconnected)
  have hOuterFr : Disjoint outer (frontier U) := by
    apply disjoint_left.mpr
    rintro x (hx | hx) hf
    · have hSide := (hBoundary x ⟨⟨hx.1.1, hx.1.2.trans hε⟩, hx.2⟩).mp hf
      exact hSide.elim (fun h => hx.1.2.ne h.1) (fun h => hx.1.2.not_ge h.2)
    · have hSide := (hBoundary x ⟨hx.1, ⟨hx.2.1, hx.2.2.trans hε⟩⟩).mp hf
      exact hSide.elim (fun h => hx.2.2.not_ge h.2) (fun h => hx.2.2.ne h.1)
  have hOuterDisjoint : Disjoint outer U :=
    (preconnected_avoiding_frontier_side U outer hU hOuterPre hOuterFr).resolve_left
      fun h => hOuter (h (Or.inl hx₀'.1))
  have hZero : (0 : ℝ × ℝ) ∈ N := ⟨⟨neg_lt_zero.mpr hε, hε⟩, ⟨neg_lt_zero.mpr hε, hε⟩⟩
  have hRoot' := hRoot.1
  obtain ⟨x, hxN, hxU⟩ := mem_closure_iff_nhds.mp hRoot' N (hNopen.mem_nhds hZero)
  have hx : x ∈ corner := by
    have hxN₁ : x.1 ∈ Ioo (-ε) ε := hxN.1
    have hxN₂ : x.2 ∈ Ioo (-ε) ε := hxN.2
    have h₁ : 0 ≤ x.1 := le_of_not_gt
      fun hn => disjoint_left.mp hOuterDisjoint (Or.inl ⟨⟨hxN₁.1, hn⟩, hxN₂⟩) hxU
    have h₂ : 0 ≤ x.2 := le_of_not_gt
      fun hn => disjoint_left.mp hOuterDisjoint (Or.inr ⟨hxN₁, ⟨hxN₂.1, hn⟩⟩) hxU
    have hNot : x ∉ frontier U := by
      rw [hU.frontier_eq]
      exact fun h => h.2 hxU
    have hP₁ : 0 < x.1 := lt_of_le_of_ne h₁
      fun h => hNot ((hBoundary x hxN).mpr (Or.inl ⟨h.symm, h₂⟩))
    have hP₂ : 0 < x.2 := lt_of_le_of_ne h₂
      fun h => hNot ((hBoundary x hxN).mpr (Or.inr ⟨h.symm, h₁⟩))
    exact ⟨⟨hP₁, hxN₁.2⟩, ⟨hP₂, hxN₂.2⟩⟩
  have hCornerFr : Disjoint corner (frontier U) := by
    apply disjoint_left.mpr
    intro y hy hf
    have hy₁ : y.1 ∈ Ioo 0 ε := hy.1
    have hy₂ : y.2 ∈ Ioo 0 ε := hy.2
    have hYN : y ∈ N := ⟨⟨(neg_lt_zero.mpr hε).trans hy₁.1, hy₁.2⟩, ⟨(neg_lt_zero.mpr hε).trans hy₂.1, hy₂.2⟩⟩
    exact ((hBoundary y hYN).mp hf).elim (fun h => hy₁.1.ne' h.1) (fun h => hy₂.1.ne' h.1)
  exact (preconnected_avoiding_frontier_side U corner hU
    ((convex_Ioo 0 ε).isPreconnected.prod (convex_Ioo 0 ε).isPreconnected) hCornerFr).resolve_right
      fun hd => disjoint_left.mp hd hx hxU

/-- An edge-free diagonal from an extremal corner into its inner
quadrant lies in the bounded component once that local quadrant is
identified. -/
theorem open_corner_diagonal_subset_polygon_interior
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    (hCorner : Ioo 0 ε ×ˢ Ioo 0 ε ⊆ U)
    (w : ℝ × ℝ) (h₁ : 0 < w.1) (h₂ : 0 < w.2)
    (hClean : Disjoint (openSegment ℝ 0 w) (frontier U)) :
    openSegment ℝ 0 w ⊆ U := by
  let t := min (ε / (2 * max w.1 w.2)) (1 / 2)
  have hm : 0 < max w.1 w.2 := h₁.trans_le (le_max_left _ _)
  have ht : 0 < t := lt_min (div_pos hε (by positivity)) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hBound : t * max w.1 w.2 < ε := by
    have he := (le_div_iff₀ (show 0 < 2 * max w.1 w.2 by positivity)).mp
      (min_le_left (ε / (2 * max w.1 w.2)) (1 / 2))
    nlinarith
  have hPoint : t • w ∈ openSegment ℝ 0 w := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨t, ⟨ht, ht1⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
  have hPointU : t • w ∈ U := hCorner
    ⟨⟨mul_pos ht h₁, (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le).trans_lt hBound⟩,
      ⟨mul_pos ht h₂, (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le).trans_lt hBound⟩⟩
  exact (preconnected_avoiding_frontier_side U _ hU
    (convex_openSegment (𝕜 := ℝ) (0 : ℝ × ℝ) w).isPreconnected hClean).resolve_right
      fun h => disjoint_left.mp h hPoint hPointU

/-- A supporting linear functional on the frontier of a bounded open
region also bounds the region on the same side. -/
theorem not_mem_bounded_open_of_below_supporting_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (hBounded : Bornology.IsBounded U)
    (L : E →L[ℝ] ℝ) (p : E) (hBound : ∀ z ∈ frontier U, L p ≤ L z)
    {x : E} (hx : L x < L p) : x ∉ U := by
  let V := L ⁻¹' Iio (L p)
  have hDisj : Disjoint V (frontier U) := disjoint_left.mpr
    fun _ hz hf => (show L _ < L p from hz).not_ge (hBound _ hf)
  have hConn : IsPreconnected V := ((convex_Iio (L p)).linear_preimage L.toLinearMap).isPreconnected
  have hOutside : Disjoint V U := (preconnected_avoiding_frontier_side U V hU hConn hDisj).resolve_left
    (by
      intro sub
      obtain ⟨M, hM, hLe⟩ := hBounded.exists_pos_norm_le
      let v := x - p
      have hL : L v < 0 := by rw [map_sub]; exact sub_neg.mpr hx
      have hNZ : v ≠ 0 := fun h => hL.ne (h ▸ L.map_zero)
      have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hNZ
      let r := (M + ‖p‖ + 1) / ‖v‖
      have hr : 0 < r := div_pos (by positivity) hNorm
      have hz : p + r • v ∈ V := by
        change L (p + r • v) < L p
        rw [map_add, map_smul, smul_eq_mul]
        exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr hL)
      have hNormBig : ‖r • v‖ = M + ‖p‖ + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, div_mul_cancel₀ _ hNorm.ne']
      have hSub : r • v = (p + r • v) - p := by simp
      rw [hSub] at hNormBig
      linarith [norm_sub_le (p + r • v) p, hLe _ (sub hz)])
  exact disjoint_left.mp hOutside hx

/-- An empty corner triangle is carried by the inside component from
the local positive corner; its open base is also interior when the
base misses the frontier. -/
theorem open_ear_base_subset_polygon_interior
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    (hCorner : Ioo 0 ε ×ˢ Ioo 0 ε ⊆ U)
    (hTri : Disjoint {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1} (frontier U))
    (hBase : Disjoint (openSegment ℝ ((1 : ℝ), 0) (0, 1)) (frontier U)) :
    openSegment ℝ ((1 : ℝ), 0) (0, 1) ⊆ U := by
  let T := {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1}
  let F := (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
  let G := (ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap
  have hT : Convex ℝ T :=
    ((convex_Ioi (0 : ℝ)).linear_preimage F).inter
      (((convex_Ioi (0 : ℝ)).linear_preimage G).inter ((convex_Iio (1 : ℝ)).linear_preimage (F + G)))
  let p := min (ε / 2) (1 / 4)
  have hp : 0 < p := lt_min (half_pos hε) (by norm_num)
  have hpε : p < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hp₁ : p + p < 1 := by
    have h := min_le_right (ε / 2) (1 / 4 : ℝ)
    linarith
  have hpT : (p, p) ∈ T := ⟨hp, hp, hp₁⟩
  have hpU : (p, p) ∈ U := hCorner ⟨⟨hp, hpε⟩, ⟨hp, hpε⟩⟩
  have hIn : T ⊆ U :=
    (preconnected_avoiding_frontier_side U T hU hT.isPreconnected hTri).resolve_right
      fun hd => disjoint_left.mp hd hpT hpU
  intro x hx
  have hx' : 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 = 1 := by
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [AffineMap.lineMap_apply_module]
    change 0 < (1 - t) * 1 + t * 0 ∧ 0 < (1 - t) * 0 + t * 1 ∧
      (1 - t) * 1 + t * 0 + ((1 - t) * 0 + t * 1) = 1
    exact ⟨by linarith [ht.2], by linarith [ht.1], by ring⟩
  have hImage : (fun s : ℝ => s • x) '' Ioo 0 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    apply hIn
    exact ⟨mul_pos ht.1 hx'.1, mul_pos ht.1 hx'.2.1,
      by change t * x.1 + t * x.2 < 1
         rw [← mul_add, hx'.2.2, mul_one]
         exact ht.2⟩
  have hClose : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hxClose : x ∈ closure U := by
    have h := closure_mono hImage
      (mem_closure_image (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => x))).continuousAt hClose)
    simpa only [one_smul] using h
  by_contra hNot
  apply disjoint_left.mp hBase hx
  rw [hU.frontier_eq]
  exact ⟨hxClose, hNot⟩

end WP.Spectral.RelativeGeodesic

end

/-! A segment with both endpoints outside a proposed polygon ear cannot
enter the ear interior through its base alone. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- If both first exits of a line segment from an open set would have to
occur on the same affine level, the segment cannot meet the open set. -/
theorem disjoint_segment_open_of_frontier_on_single_level
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U)
    (L : E →L[ℝ] ℝ) (c : ℝ) (hOff : ∀ x ∈ U, L x ≠ c)
    (p q : E) (hp : p ∉ U) (hq : q ∉ U)
    (hBoundary : ∀ x ∈ segment ℝ p q, x ∈ frontier U → L x = c) :
    Disjoint (segment ℝ p q) U := by
  let F : ℝ → E := AffineMap.lineMap p q
  have hF : Continuous F := by
    have h : F = fun t : ℝ => t • (q - p) + p :=
      funext fun t => AffineMap.lineMap_apply_module' p q t
    rw [h]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hImage : segment ℝ p q = F '' Icc 0 1 := segment_eq_image_lineMap ℝ p q
  have h0 : F 0 ∉ U := by simpa [F] using hp
  have h1 : F 1 ∉ U := by simpa [F] using hq
  apply disjoint_left.mpr
  rw [hImage]
  rintro _ ⟨t, ht, rfl⟩ htU
  obtain ⟨v, hv, hvF, _⟩ := WP.Topology.PlanarFirstExit.exists_firstExit hU hF ht.2 htU h1
  let G (s : ℝ) := F (-s)
  have hG : Continuous G := hF.comp continuous_neg
  have htG : G (-t) ∈ U := by simpa only [G, neg_neg] using htU
  have h0G : G 0 ∉ U := by simpa only [G, neg_zero] using h0
  obtain ⟨s, hs, hsF, _⟩ := WP.Topology.PlanarFirstExit.exists_firstExit hU hG
    (neg_nonpos.mpr ht.1) htG h0G
  have hu : -s < t := by linarith [hs.1]
  have hUs : -s ∈ Icc (0 : ℝ) 1 := ⟨neg_nonneg.mpr hs.2, hu.le.trans ht.2⟩
  have hVs : v ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hv.1.le, hv.2⟩
  have hLU : L (F (-s)) = c := hBoundary _ (hImage.symm ▸ mem_image_of_mem F hUs) hsF
  have hLV : L (F v) = c := hBoundary _ (hImage.symm ▸ mem_image_of_mem F hVs) hvF
  have hLin (w : ℝ) : L (F w) = w * (L q - L p) + L p := by
    rw [show F w = w • (q - p) + p from AffineMap.lineMap_apply_module' p q w]
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
  rw [hLin] at hLU hLV
  have hTimes : v - (-s) ≠ 0 := sub_ne_zero.mpr (hu.trans hv.1).ne'
  have hEq : (v - (-s)) * (L q - L p) = 0 := by linear_combination hLV - hLU
  have hConst : L q - L p = 0 := (mul_eq_zero.mp hEq).resolve_left hTimes
  apply hOff (F t) htU
  rw [hLin, hConst, mul_zero, zero_add]
  simpa only [hConst, mul_zero, zero_add] using hLU

private def openEarTriangle (height : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < height}

private def closedEarTriangle (height : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ height}

/-- In normalized triangle coordinates, an edge with no endpoint in the
open ear and no contact with the two non-base sides away from their base
endpoints is disjoint from the open ear. -/
theorem disjoint_segment_open_ear_triangle
    (height : ℝ) (p q : ℝ × ℝ)
    (hp : p ∉ openEarTriangle height) (hq : q ∉ openEarTriangle height)
    (hSides : ∀ x ∈ segment ℝ p q, x ∈ closedEarTriangle height →
      (x.1 = 0 ∨ x.2 = 0) → x.1 + x.2 = height) :
    Disjoint (segment ℝ p q) (openEarTriangle height) := by
  let U := openEarTriangle height
  let C := closedEarTriangle height
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hC : IsClosed C :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hUC : U ⊆ C := fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hClosure : closure U ⊆ C := closure_minimal hUC hC
  apply disjoint_segment_open_of_frontier_on_single_level U hU L height (fun _ hx => hx.2.2.ne) p q hp hq
  intro x hx hFront
  rw [hU.frontier_eq] at hFront
  have hClosed := hClosure hFront.1
  change x.1 + x.2 = height
  by_contra hBase
  have hlt : x.1 + x.2 < height := lt_of_le_of_ne hClosed.2.2 hBase
  by_cases h₁ : x.1 = 0
  · exact hBase (hSides x hx hClosed (Or.inl h₁))
  by_cases h₂ : x.2 = 0
  · exact hBase (hSides x hx hClosed (Or.inr h₂))
  exact hFront.2 ⟨lt_of_le_of_ne hClosed.1 (fun he => h₁ he.symm),
    lt_of_le_of_ne hClosed.2.1 (fun he => h₂ he.symm), hlt⟩

/-- An innermost vertex of a corner triangle yields a clean radial
diagonal. The boundary edges may run along either corner side, or
avoid both sides away from the original base. -/
theorem exists_clean_diagonal_to_nearest_corner_vertex {ι : Type*}
    (V : Finset (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hp : ∀ i, p i ∈ V) (hq : ∀ i, q i ∈ V)
    (hNonempty : ∃ z ∈ V, z ∈ openEarTriangle 1)
    (hSides : ∀ i, segment ℝ (p i) (q i) ⊆ {x | x.1 = 0 ∨ x.2 = 0} ∨
      ∀ x ∈ segment ℝ (p i) (q i), x ∈ closedEarTriangle 1 →
        (x.1 = 0 ∨ x.2 = 0) → x.1 + x.2 = 1) :
    ∃ w ∈ V, w ∈ openEarTriangle 1 ∧
      ∀ i, Disjoint (openSegment ℝ 0 w) (segment ℝ (p i) (q i)) := by
  classical
  let W := V.filter (· ∈ openEarTriangle 1)
  obtain ⟨z, hz, hz'⟩ := hNonempty
  have hW : W.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hz'⟩⟩
  obtain ⟨w, hw, hMin⟩ := W.exists_min_image (fun x => x.1 + x.2) hW
  have hw' := Finset.mem_filter.mp hw
  let height := w.1 + w.2
  have hHeight : 0 < height := add_pos hw'.2.1 hw'.2.2.1
  have hLt : height < 1 := hw'.2.2.2
  have hNoVertex (x : ℝ × ℝ) (hx : x ∈ V) : x ∉ openEarTriangle height := by
    intro hIn
    exact hIn.2.2.not_ge (hMin x (Finset.mem_filter.mpr ⟨hx, hIn.1, hIn.2.1, hIn.2.2.trans hLt⟩))
  have hDiagonal : openSegment ℝ 0 w ⊆ openEarTriangle height := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
    exact ⟨mul_pos ht.1 hw'.2.1, mul_pos ht.1 hw'.2.2.1,
      by change t * w.1 + t * w.2 < height
         rw [← mul_add]
         exact mul_lt_of_lt_one_left hHeight ht.2⟩
  refine ⟨w, hw'.1, hw'.2, ?_⟩
  intro i
  apply Disjoint.mono_left hDiagonal
  rcases hSides i with hEdge | hCross
  · exact disjoint_left.mpr fun x hx hseg =>
      (hEdge hseg).elim hx.1.ne' hx.2.1.ne'
  · apply Disjoint.symm
    apply disjoint_segment_open_ear_triangle height _ _ (hNoVertex _ (hp i)) (hNoVertex _ (hq i))
    intro x hx hxC hAx
    have hBad := hCross x hx ⟨hxC.1, hxC.2.1, hxC.2.2.trans hLt.le⟩ hAx
    exact False.elim (hLt.not_ge (hBad ▸ hxC.2.2))

/-- A vertex on the open base or inside the corner triangle yields
diagonal. The boundary edges may run along either corner side, or
avoid both sides away from the original base. -/
theorem exists_clean_diagonal_to_nearest_vertex_including_base {ι : Type*}
    (V : Finset (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hp : ∀ i, p i ∈ V) (hq : ∀ i, q i ∈ V)
    (hNonempty : ∃ z ∈ V, 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 ≤ 1)
    (hSides : ∀ i, segment ℝ (p i) (q i) ⊆ {x | x.1 = 0 ∨ x.2 = 0} ∨
      ∀ x ∈ segment ℝ (p i) (q i), x ∈ closedEarTriangle 1 →
        (x.1 = 0 ∨ x.2 = 0) → x.1 + x.2 = 1) :
    ∃ w ∈ V, 0 < w.1 ∧ 0 < w.2 ∧ w.1 + w.2 ≤ 1 ∧
      ∀ i, Disjoint (openSegment ℝ 0 w) (segment ℝ (p i) (q i)) := by
  classical
  let W := V.filter fun z => 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 ≤ 1
  obtain ⟨z, hz, hz'⟩ := hNonempty
  have hW : W.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, hz'⟩⟩
  obtain ⟨w, hw, hMin⟩ := W.exists_min_image (fun x => x.1 + x.2) hW
  have hw' := Finset.mem_filter.mp hw
  let height := w.1 + w.2
  have hHeight : 0 < height := add_pos hw'.2.1 hw'.2.2.1
  have hLe : height ≤ 1 := hw'.2.2.2
  have hNoVertex (x : ℝ × ℝ) (hx : x ∈ V) : x ∉ openEarTriangle height := by
    intro hIn
    exact hIn.2.2.not_ge (hMin x (Finset.mem_filter.mpr ⟨hx, hIn.1, hIn.2.1, hIn.2.2.le.trans hLe⟩))
  have hDiagonal : openSegment ℝ 0 w ⊆ openEarTriangle height := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
    exact ⟨mul_pos ht.1 hw'.2.1, mul_pos ht.1 hw'.2.2.1,
      by change t * w.1 + t * w.2 < height
         rw [← mul_add]
         exact mul_lt_of_lt_one_left hHeight ht.2⟩
  refine ⟨w, hw'.1, hw'.2.1, hw'.2.2.1, hLe, ?_⟩
  intro i
  apply Disjoint.mono_left hDiagonal
  rcases hSides i with hEdge | hCross
  · exact disjoint_left.mpr fun x hx hseg =>
      (hEdge hseg).elim hx.1.ne' hx.2.1.ne'
  · apply Disjoint.symm
    apply disjoint_segment_open_ear_triangle height _ _ (hNoVertex _ (hp i)) (hNoVertex _ (hq i))
    intro x hx hxC hAx
    have hBad := hCross x hx ⟨hxC.1, hxC.2.1, hxC.2.2.trans hLe⟩ hAx
    exact le_antisymm hxC.2.2 (hLe.trans hBad.ge)

/-- If a segment misses the open corner triangle and its endpoints miss
the open base, then it cannot cross the open base unless it already
lies on the base line. -/
theorem disjoint_segment_open_ear_base
    (p q : ℝ × ℝ)
    (hInterior : Disjoint (segment ℝ p q) (openEarTriangle 1))
    (hp : p ∉ openSegment ℝ ((1 : ℝ), 0) (0, 1))
    (hq : q ∉ openSegment ℝ ((1 : ℝ), 0) (0, 1))
    (hBase : p.1 + p.2 ≠ 1 ∨ q.1 + q.2 ≠ 1) :
    Disjoint (segment ℝ p q) (openSegment ℝ ((1 : ℝ), 0) (0, 1)) := by
  apply disjoint_left.mpr
  intro x hx hX
  have hX' : 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 = 1 := by
    rw [openSegment_eq_image_lineMap] at hX
    obtain ⟨t, ht, rfl⟩ := hX
    rw [AffineMap.lineMap_apply_module]
    change 0 < (1 - t) * 1 + t * 0 ∧ 0 < (1 - t) * 0 + t * 1 ∧
      (1 - t) * 1 + t * 0 + ((1 - t) * 0 + t * 1) = 1
    constructor
    · linarith [ht.2]
    · exact ⟨by linarith [ht.1], by ring⟩
  have hUpper (z : ℝ × ℝ) (hz : z ∈ segment ℝ p q) : 1 ≤ z.1 + z.2 := by
    by_contra! hlow
    let H (t : ℝ) : ℝ × ℝ := AffineMap.lineMap x z t
    have hH : Continuous H := by
      have hEq : H = fun t : ℝ => t • (z - x) + x :=
        funext fun t => AffineMap.lineMap_apply_module' x z t
      rw [hEq]
      exact (continuous_id.smul continuous_const).add continuous_const
    let V : Set ℝ := {t | 0 < (H t).1 ∧ 0 < (H t).2}
    have hV : IsOpen V := (isOpen_lt continuous_const hH.fst).inter (isOpen_lt continuous_const hH.snd)
    have hV0 : (0 : ℝ) ∈ V := by
      change 0 < (AffineMap.lineMap x z 0).1 ∧ 0 < (AffineMap.lineMap x z 0).2
      rw [AffineMap.lineMap_apply_zero]
      exact ⟨hX'.1, hX'.2.1⟩
    have hClose : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨t, htV, htI⟩ := mem_closure_iff_nhds.mp hClose V (hV.mem_nhds hV0)
    have htSeg : H t ∈ segment ℝ p q := by
      apply (convex_segment p q).segment_subset hx hz
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem H ⟨htI.1.le, htI.2.le⟩
    have htSmall : (H t).1 + (H t).2 < 1 := by
      change (AffineMap.lineMap x z t).1 + (AffineMap.lineMap x z t).2 < 1
      rw [AffineMap.lineMap_apply_module]
      change (1 - t) * x.1 + t * z.1 + ((1 - t) * x.2 + t * z.2) < 1
      nlinarith [mul_pos htI.1 (sub_pos.mpr hlow), hX'.2.2]
    exact disjoint_left.mp hInterior htSeg ⟨htV.1, htV.2, htSmall⟩
  have hp' := hUpper p (left_mem_segment ℝ p q)
  have hq' := hUpper q (right_mem_segment ℝ p q)
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he
    apply hp
    rwa [← he, AffineMap.lineMap_apply_zero] at hX)
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he
    apply hq
    rwa [he, AffineMap.lineMap_apply_one] at hX)
  have hSum := hX'.2.2
  rw [AffineMap.lineMap_apply_module] at hSum
  change (1 - t) * p.1 + t * q.1 + ((1 - t) * p.2 + t * q.2) = 1 at hSum
  rcases hBase with h | h
  · have hPos := mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr (lt_of_le_of_ne hp' h.symm))
    have hNonneg := mul_nonneg ht₀.le (sub_nonneg.mpr hq')
    nlinarith
  · have hPos := mul_pos ht₀ (sub_pos.mpr (lt_of_le_of_ne hq' h.symm))
    have hNonneg := mul_nonneg (sub_nonneg.mpr ht₁.le) (sub_nonneg.mpr hp')
    nlinarith

/-- A collinear edge meeting the open base with neither endpoint there
contains both base endpoints. This covers redundant alignment without
a generic-position hypothesis on a simple polygon. -/
theorem normalized_ear_base_endpoints_of_collinear_intersection
    (p q : ℝ × ℝ) (hP : p.1 + p.2 = 1) (hQ : q.1 + q.2 = 1)
    (hp : p.1 ∉ Ioo (0 : ℝ) 1) (hq : q.1 ∉ Ioo (0 : ℝ) 1)
    (x : ℝ × ℝ) (hx : x ∈ segment ℝ p q) (hx' : x.1 ∈ Ioo (0 : ℝ) 1) :
    (1, 0) ∈ segment ℝ p q ∧ (0, 1) ∈ segment ℝ p q := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.toAffineMap
  have hImage : (fun y : ℝ × ℝ => y.1) '' segment ℝ p q =
      Icc (min p.1 q.1) (max p.1 q.1) := by
    change L '' segment ℝ p q = Icc (min (L p) (L q)) (max (L p) (L q))
    rw [image_segment, segment_eq_Icc']
  have hB : x.1 ∈ Icc (min p.1 q.1) (max p.1 q.1) :=
    hImage ▸ mem_image_of_mem (fun y : ℝ × ℝ => y.1) hx
  have hLower : min p.1 q.1 ≤ 0 := by
    by_contra! h
    have hh := lt_min_iff.mp h
    have ha : 1 ≤ p.1 := le_of_not_gt fun ha => hp ⟨hh.1, ha⟩
    have hb : 1 ≤ q.1 := le_of_not_gt fun hb => hq ⟨hh.2, hb⟩
    exact hx'.2.not_ge ((le_min ha hb).trans hB.1)
  have hUpper : 1 ≤ max p.1 q.1 := by
    by_contra! h
    have hh := max_lt_iff.mp h
    have ha : p.1 ≤ 0 := le_of_not_gt fun ha => hp ⟨ha, hh.1⟩
    have hb : q.1 ≤ 0 := le_of_not_gt fun hb => hq ⟨hb, hh.2⟩
    exact hx'.1.not_ge (hB.2.trans (max_le ha hb))
  have hSum (z : ℝ × ℝ) (hz : z ∈ segment ℝ p q) : z.1 + z.2 = 1 := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, _, rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module]
    change (1 - t) * p.1 + t * q.1 + ((1 - t) * p.2 + t * q.2) = 1
    linear_combination (1 - t) * hP + t * hQ
  have hGet (a : ℝ) (ha : a ∈ Icc (min p.1 q.1) (max p.1 q.1)) :
      (a, 1 - a) ∈ segment ℝ p q := by
    obtain ⟨z, hz, he⟩ := hImage.symm ▸ ha
    have hEq : z = (a, 1 - a) := Prod.ext he (by linarith [hSum z hz])
    exact hEq ▸ hz
  exact ⟨by simpa using hGet 1 ⟨hLower.trans zero_le_one, hUpper⟩,
    by simpa using hGet 0 ⟨hLower, zero_le_one.trans hUpper⟩⟩

end WP.Spectral.RelativeGeodesic

end

/-! The two sides of an original simple polygon corner become the
coordinate sides of a normalized triangle under one affine chart. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- The actual two edges at any corner determine an invertible affine
coordinate in the plane. -/
theorem exists_affine_coordinates_of_closed_polygon_corner
    {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m + 3)) :
    ∃ e : Plane ≃ᴬ[ℝ] (ℝ × ℝ),
      e (P.vertex i) = 0 ∧ e (P.vertex (i - 1)) = (1, 0) ∧
      e (P.vertex (i + 1)) = (0, 1) := by
  let o := P.vertex i
  let u := P.vertex (i - 1) - o
  let v := P.vertex (i + 1) - o
  have hDet : Plane.det u v ≠ 0 := P.corner i
  let A : (ℝ × ℝ) →ₗ[ℝ] Plane :=
    { toFun := fun x => x.1 • u + x.2 • v
      map_add' := by intro x y; change (x.1 + y.1) • u + (x.2 + y.2) • v =
          (x.1 • u + x.2 • v) + (y.1 • u + y.2 • v); module
      map_smul' := by intro t x; change (t * x.1) • u + (t * x.2) • v =
          t • (x.1 • u + x.2 • v); module }
  have hInj : Injective A := by
    intro x y he
    change x.1 • u + x.2 • v = y.1 • u + y.2 • v at he
    have h₁ := congrArg (fun z => Plane.det z v) he
    have h₂ := congrArg (fun z => Plane.det u z) he
    simp only [Plane.det_add_left, Plane.det_smul_left, Plane.det_self, mul_zero, add_zero] at h₁
    simp only [Plane.det_add_right, Plane.det_smul_right, Plane.det_self, mul_zero, zero_add] at h₂
    exact Prod.ext (mul_right_cancel₀ hDet h₁) (mul_right_cancel₀ hDet h₂)
  have hSurj : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin]
      simp)).mp hInj
  let E := (LinearEquiv.ofBijective A ⟨hInj, hSurj⟩).toContinuousLinearEquiv
  let e := E.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.vaddConst ℝ o)
  have he (z : ℝ × ℝ) : e z = z.1 • u + z.2 • v + o := rfl
  refine ⟨e.symm, e.symm_apply_eq.mpr ?_, e.symm_apply_eq.mpr ?_, e.symm_apply_eq.mpr ?_⟩
  · rw [he]
    simp [o]
  · rw [he]
    simp [u, o]
  · rw [he]
    simp [v, o]

private theorem segment_prod_axis (x : ℝ × ℝ) (h : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1) :
    (x.1 = 0 → x ∈ segment ℝ (0 : ℝ × ℝ) (0, 1)) ∧
    (x.2 = 0 → x ∈ segment ℝ (1, 0) (0 : ℝ × ℝ)) := by
  constructor
  · intro h₁
    rw [segment_eq_image_lineMap]
    refine ⟨x.2, ⟨h.2.1, ?_⟩, ?_⟩
    · simpa only [h₁, zero_add] using h.2.2
    · rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
      exact Prod.ext (by simpa using h₁.symm) (by simp)
  · intro h₂
    rw [segment_eq_image_lineMap]
    refine ⟨1 - x.1, ⟨sub_nonneg.mpr ?_, sub_le_self _ h.1⟩, ?_⟩
    · simpa only [h₂, add_zero] using h.2.2
    · rw [AffineMap.lineMap_apply_module, smul_zero, add_zero]
      exact Prod.ext (by simp) (by simpa using h₂.symm)

/-- In normalized corner coordinates each edge is a corner side or can
meet the two side segments only at their far endpoints. -/
theorem closed_polygon_normalized_corner_edge_avoidance
    {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m + 3))
    (e : Plane ≃ᴬ[ℝ] (ℝ × ℝ))
    (hO : e (P.vertex i) = 0) (hA : e (P.vertex (i - 1)) = (1, 0))
    (hB : e (P.vertex (i + 1)) = (0, 1)) :
    ∀ j : ZMod (m + 3),
      segment ℝ (e (P.vertex j)) (e (P.vertex (j + 1))) ⊆ {x | x.1 = 0 ∨ x.2 = 0} ∨
      ∀ x ∈ segment ℝ (e (P.vertex j)) (e (P.vertex (j + 1))),
        (0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1) →
          (x.1 = 0 ∨ x.2 = 0) → x.1 + x.2 = 1 := by
  intro j
  by_cases hj₁ : j = i
  · subst j
    left
    rw [hO, hB, segment_eq_image_lineMap]
    rintro _ ⟨t, _, rfl⟩
    left
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
    simp
  by_cases hj₂ : j = i - 1
  · subst j
    left
    rw [sub_add_cancel, hO, hA, segment_eq_image_lineMap]
    rintro _ ⟨t, _, rfl⟩
    right
    rw [AffineMap.lineMap_apply_module, smul_zero, add_zero]
    simp
  right
  intro x hx hTri hSide
  have hImage (k : ZMod (m + 3)) : e '' P.edge k =
      segment ℝ (e (P.vertex k)) (e (P.vertex (k + 1))) :=
    image_segment ℝ e.toAffineEquiv.toAffineMap _ _
  let z := e.symm x
  have hzJ : z ∈ P.edge j := by
    obtain ⟨y, hy, he⟩ := hImage j ▸ hx
    change e.symm x ∈ P.edge j
    rw [e.symm_apply_eq.mpr he.symm]
    exact hy
  have hNoO : z ≠ P.vertex i := by
    intro he
    have hMem : z ∈ P.edge i := he.symm ▸ ClosedPolygon.vertex_mem_edge (P := P) (i := i)
    have hM := P.edges_meet j i hj₁ ⟨hzJ, hMem⟩
    rw [he] at hM
    rcases hM with h | h
    · exact hj₁ (P.vertex_inj h).symm
    · exact hj₂ (eq_sub_of_add_eq (P.vertex_inj h).symm)
  rcases hSide with hAxis | hAxis
  · have hSeg := (segment_prod_axis x hTri).1 hAxis
    have hMem : z ∈ P.edge i := by
      have he : x ∈ e '' P.edge i := by rwa [hImage, hO, hB]
      obtain ⟨y, hy, he'⟩ := he
      change e.symm x ∈ _
      rw [e.symm_apply_eq.mpr he'.symm]
      exact hy
    have hM := P.edges_meet i j (fun h => hj₁ h.symm) ⟨hMem, hzJ⟩
    rcases hM with h | h
    · exact False.elim (hNoO h)
    · have hxB : x = (0, 1) := (e.apply_symm_apply x).symm.trans ((congrArg e h).trans hB)
      simp [hxB]
  · have hSeg := (segment_prod_axis x hTri).2 hAxis
    have hMem : z ∈ P.edge (i - 1) := by
      have he : x ∈ e '' P.edge (i - 1) := by rwa [hImage, sub_add_cancel, hA, hO]
      obtain ⟨y, hy, he'⟩ := he
      change e.symm x ∈ _
      rw [e.symm_apply_eq.mpr he'.symm]
      exact hy
    have hM := P.edges_meet (i - 1) j (fun h => hj₂ h.symm) ⟨hMem, hzJ⟩
    rw [sub_add_cancel] at hM
    rcases hM with h | h
    · have hxA : x = (1, 0) := (e.apply_symm_apply x).symm.trans ((congrArg e h).trans hA)
      simp [hxA]
    · exact False.elim (hNoO h)

/-- The normalized polygon carrier in a small box around a corner is
exactly the two nonnegative coordinate rays. -/
theorem closed_polygon_normalized_corner_local_rays
    {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m + 3))
    (e : Plane ≃ᴬ[ℝ] (ℝ × ℝ))
    (hO : e (P.vertex i) = 0) (hA : e (P.vertex (i - 1)) = (1, 0))
    (hB : e (P.vertex (i + 1)) = (0, 1)) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
      x ∈ e '' P.carrier ↔ (x.1 = 0 ∧ 0 ≤ x.2) ∨ (x.2 = 0 ∧ 0 ≤ x.1) := by
  let J := {j : ZMod (m + 3) // j ≠ i ∧ j ≠ i - 1}
  let K := ⋃ j : J, e '' P.edge j.val
  have hEdgeCompact (j : ZMod (m + 3)) : IsCompact (P.edge j) := by
    rw [ClosedPolygon.edge, segment_eq_image_lineMap ℝ]
    exact isCompact_Icc.image (AffineMap.continuous_of_finiteDimensional _)
  have hK : IsCompact K := isCompact_iUnion (fun j : J => (hEdgeCompact j.val).image e.continuous)
  have hI (j : ZMod (m + 3)) : e '' P.edge j =
      segment ℝ (e (P.vertex j)) (e (P.vertex (j + 1))) :=
    image_segment ℝ e.toAffineEquiv.toAffineMap _ _
  have hKi : (0 : ℝ × ℝ) ∉ K := by
    intro hz
    obtain ⟨j, ⟨z, hz, he⟩⟩ := mem_iUnion.mp hz
    have hZ : z = P.vertex i := e.injective (he.trans hO.symm)
    have hJ : P.vertex i ∈ P.edge j.val := hZ ▸ hz
    have hM := P.edges_meet j.val i j.property.1
      ⟨hJ, ClosedPolygon.vertex_mem_edge (P := P) (i := i)⟩
    rcases hM with h | h
    · exact j.property.1 (P.vertex_inj h).symm
    · exact j.property.2 (eq_sub_of_add_eq (P.vertex_inj h).symm)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl 0 hKi
  let ε := min r 1
  have hε : 0 < ε := lt_min hr zero_lt_one
  have hεr : ε ≤ r := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hEdgeB : e '' P.edge i = segment ℝ (0 : ℝ × ℝ) (0, 1) := by rw [hI, hO, hB]
  have hEdgeA : e '' P.edge (i - 1) = segment ℝ (1, 0) (0 : ℝ × ℝ) := by
    rw [hI, sub_add_cancel, hA, hO]
  refine ⟨ε, hε, ?_⟩
  intro x hx
  have hNear : x ∈ Metric.ball (0 : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    change dist x.1 0 < r ∧ dist x.2 0 < r
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_lt, abs_lt]
    exact ⟨⟨(neg_le_neg hεr).trans_lt hx.1.1, hx.1.2.trans_le hεr⟩,
      ⟨(neg_le_neg hεr).trans_lt hx.2.1, hx.2.2.trans_le hεr⟩⟩
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
    have hMem := mem_image_of_mem e hzj
    by_cases hj : j = i
    · subst j
      rw [hEdgeB, segment_eq_image_lineMap] at hMem
      obtain ⟨t, ht, hEq⟩ := hMem
      rw [← hEq, AffineMap.lineMap_apply_module, smul_zero, zero_add]
      exact Or.inl ⟨by simp, by simpa only [Prod.smul_snd, smul_eq_mul, mul_one] using ht.1⟩
    by_cases hj' : j = i - 1
    · subst j
      rw [hEdgeA, segment_eq_image_lineMap] at hMem
      obtain ⟨t, ht, hEq⟩ := hMem
      rw [← hEq, AffineMap.lineMap_apply_module, smul_zero, add_zero]
      exact Or.inr ⟨by simp, by simpa only [Prod.smul_fst, smul_eq_mul, mul_one] using sub_nonneg.mpr ht.2⟩
    exact False.elim (hball hNear (mem_iUnion.mpr ⟨⟨j, hj, hj'⟩, hMem⟩))
  · have hX₁ : x.1 ≤ 1 := hx.1.2.le.trans hε1
    have hX₂ : x.2 ≤ 1 := hx.2.2.le.trans hε1
    rintro (⟨h₁, h₂⟩ | ⟨h₂, h₁⟩)
    · have hAx : x ∈ e '' P.edge i := by
        rw [hEdgeB]
        exact (segment_prod_axis x ⟨h₁.ge, h₂, by simpa only [h₁, zero_add] using hX₂⟩).1 h₁
      exact image_mono (subset_iUnion P.edge i) hAx
    · have hAx : x ∈ e '' P.edge (i - 1) := by
        rw [hEdgeA]
        exact (segment_prod_axis x ⟨h₁, h₂.ge, by simpa only [h₂, add_zero] using hX₁⟩).2 h₂
      exact image_mono (subset_iUnion P.edge (i - 1)) hAx

end WP.Spectral.RelativeGeodesic

end

/-! A generic linear direction selects an actual convex corner of an
arbitrary simple polygon, with its local inside quadrant identified. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- Any simple closed polygon has a strictly exposed vertex for a
linear functional on its ambient plane. -/
theorem exists_strictly_exposed_vertex_of_closed_polygon
    {m : ℕ} (P : ClosedPolygon m) :
    ∃ (L : Plane →L[ℝ] ℝ) (i : ZMod (m + 3)),
      ∀ j : ZMod (m + 3), j ≠ i → L (P.vertex i) < L (P.vertex j) := by
  classical
  let bad (j : ZMod (m + 3) × ZMod (m + 3)) : ℝ :=
    ((P.vertex j.2) 0 - (P.vertex j.1) 0) / ((P.vertex j.1) 1 - (P.vertex j.2) 1)
  have hFinite : (range bad).Finite := finite_range _
  have hNot : range bad ≠ univ := fun h => Set.infinite_univ (h ▸ hFinite)
  obtain ⟨c, hc⟩ := nonempty_compl.mpr hNot
  let F : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun z => z 0 + c * z 1
      map_add' := by
        intro x y
        change x 0 + y 0 + c * (x 1 + y 1) = x 0 + c * x 1 + (y 0 + c * y 1)
        ring
      map_smul' := by
        intro t x
        change t * x 0 + c * (t * x 1) = t * (x 0 + c * x 1)
        ring }
  let L : Plane →L[ℝ] ℝ := ⟨F, F.continuous_of_finiteDimensional⟩
  have hInj : Injective (L ∘ P.vertex) := by
    intro i j h
    change (P.vertex i) 0 + c * (P.vertex i) 1 = (P.vertex j) 0 + c * (P.vertex j) 1 at h
    by_cases h₂ : (P.vertex i) 1 = (P.vertex j) 1
    · have h₁ : (P.vertex i) 0 = (P.vertex j) 0 := by rw [h₂] at h; linarith
      apply P.vertex_inj
      ext t
      fin_cases t
      · exact h₁
      · exact h₂
    · have hEq : bad (i, j) = c := (div_eq_iff (sub_ne_zero.mpr h₂)).mpr (by linarith)
      exact False.elim (hc ⟨(i, j), hEq⟩)
  obtain ⟨i, _, hMin⟩ := (Finset.univ : Finset (ZMod (m + 3))).exists_min_image
    (L ∘ P.vertex) Finset.univ_nonempty
  exact ⟨L, i, fun j hj => lt_of_le_of_ne (hMin j (Finset.mem_univ j)) (fun e => hj (hInj e).symm)⟩

/-- The positive quadrant at an exposed closed polygon corner is in
the bounded Jordan component in its exact affine corner coordinates. -/
theorem closed_polygon_exposed_corner_has_interior_quadrant
    {m : ℕ} (P : ClosedPolygon m) (i : ZMod (m + 3))
    (L : Plane →L[ℝ] ℝ) (hExpose : ∀ j : ZMod (m + 3), j ≠ i → L (P.vertex i) < L (P.vertex j))
    (e : Plane ≃ᴬ[ℝ] (ℝ × ℝ))
    (hO : e (P.vertex i) = 0) (hA : e (P.vertex (i - 1)) = (1, 0))
    (hB : e (P.vertex (i + 1)) = (0, 1)) :
    ∃ ε > (0 : ℝ), Ioo 0 ε ×ˢ Ioo 0 ε ⊆ e '' inside P.carrier := by
  obtain ⟨ε, hε, hLocal⟩ := closed_polygon_normalized_corner_local_rays P i e hO hA hB
  let V := inside P.carrier
  let U := e '' V
  have hSep := jordan_curve_theorem P.isJordanCurve_carrier
  have hV : IsOpen V := hSep.isOpen_inside
  have hU : IsOpen U := e.toHomeomorph.isOpenMap V hV
  have hFront : frontier U = e '' P.carrier := by
    change frontier (e.toHomeomorph '' V) = _
    rw [← e.toHomeomorph.image_frontier, hSep.frontier_inside]
    rfl
  have hRoot : (0 : ℝ × ℝ) ∈ frontier U := by
    rw [hFront, ← hO]
    exact mem_image_of_mem _ P.vertex_mem_carrier
  have hLocal' : ∀ x ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
      x ∈ frontier U ↔ (x.1 = 0 ∧ 0 ≤ x.2) ∨ (x.2 = 0 ∧ 0 ≤ x.1) := by
    rw [hFront]
    exact hLocal
  let p := P.vertex i
  have hMin (j : ZMod (m + 3)) : L p ≤ L (P.vertex j) := by
    by_cases h : j = i
    · rw [h]
    · exact (hExpose j h).le
  have hFrontLower (x : Plane) (hx : x ∈ frontier V) : L p ≤ L x := by
    rw [hSep.frontier_inside] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    change x ∈ segment ℝ (P.vertex j) (P.vertex (j + 1)) at hj
    rw [segment_eq_image_lineMap] at hj
    obtain ⟨t, ht, rfl⟩ := hj
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hMin j)),
      mul_nonneg ht.1 (sub_nonneg.mpr (hMin (j + 1)))]
  let x₀ : ℝ × ℝ := (-ε / 2, -ε / 2)
  have hLower : -ε < -ε / 2 := by linarith
  have hUpper : -ε / 2 < 0 := by linarith
  have hx₀ : x₀ ∈ Ioo (-ε) 0 ×ˢ Ioo (-ε) 0 := ⟨⟨hLower, hUpper⟩, ⟨hLower, hUpper⟩⟩
  let Q := L.toLinearMap.comp e.symm.toAffineEquiv.linear.toLinearMap
  have hAInv : e.symm (1, 0) = P.vertex (i - 1) := e.symm_apply_eq.mpr hA.symm
  have hBInv : e.symm (0, 1) = P.vertex (i + 1) := e.symm_apply_eq.mpr hB.symm
  have hMap (x : ℝ × ℝ) : L (e.symm x) = Q x + L p := by
    have hEq := e.symm.toAffineEquiv.map_vadd (0 : ℝ × ℝ) x
    change e.symm (x + 0) = e.symm.toAffineEquiv.linear x + e.symm 0 at hEq
    rw [add_zero, e.symm_apply_eq.mpr hO.symm] at hEq
    rw [hEq, map_add]
    rfl
  have h₁ : 0 < Q (1, 0) := by
    have hNe : i - 1 ≠ i := fun he => ClosedPolygon.succ_ne_self i (by
      have h := congrArg (· + (1 : ZMod (m + 3))) he
      simpa only [sub_add_cancel] using h.symm)
    have h' := hExpose (i - 1) hNe
    rw [← hAInv, hMap] at h'
    linarith
  have h₂ : 0 < Q (0, 1) := by
    have h' := hExpose (i + 1) (ClosedPolygon.succ_ne_self i)
    rw [← hBInv, hMap] at h'
    linarith
  have hX : x₀ = (-ε / 2) • (((1, 0) : ℝ × ℝ) + (0, 1)) := by
    ext <;> simp [x₀]
  have hOut : L (e.symm x₀) < L p := by
    rw [hMap, hX, map_smul, map_add, smul_eq_mul]
    exact add_lt_of_neg_left _ (mul_neg_of_neg_of_pos hUpper (add_pos h₁ h₂))
  have hOutOld : e.symm x₀ ∉ V :=
    not_mem_bounded_open_of_below_supporting_frontier V hV hSep.isBounded_inside L p hFrontLower hOut
  have hOutNew : x₀ ∉ U := by
    rintro ⟨z, hz, he⟩
    exact hOutOld ((e.symm_apply_eq.mpr he.symm).symm ▸ hz)
  exact ⟨ε, hε, normalized_extremal_corner_positive_quadrant_inside U hU hε hRoot hLocal' hx₀ hOutNew⟩

end WP.Spectral.RelativeGeodesic

end

/-! An arbitrary simple polygon with at least four vertices has an
internal diagonal between nonconsecutive vertices. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem normalized_open_base_coords {x : ℝ × ℝ}
    (h : x ∈ openSegment ℝ ((1 : ℝ), 0) (0, 1)) :
    x.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x.2 ∧ x.1 + x.2 = 1 := by
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  rw [AffineMap.lineMap_apply_module]
  change ((1 - t) * 1 + t * 0) ∈ Ioo (0 : ℝ) 1 ∧
    0 < (1 - t) * 0 + t * 1 ∧
    (1 - t) * 1 + t * 0 + ((1 - t) * 0 + t * 1) = 1
  exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith [ht.1], by ring⟩

/-- A nontriangular simple closed polygon admits a straight diagonal
whose open segment lies in its bounded Jordan component. -/
theorem exists_closed_polygon_internal_diagonal
    {m : ℕ} (hm : 0 < m) (P : ClosedPolygon m) :
    ∃ i j : ZMod (m + 3), j ≠ i ∧ j ≠ i - 1 ∧ j ≠ i + 1 ∧
      openSegment ℝ (P.vertex i) (P.vertex j) ⊆ inside P.carrier := by
  classical
  obtain ⟨L, i, hExpose⟩ := exists_strictly_exposed_vertex_of_closed_polygon P
  obtain ⟨e, hO, hA, hB⟩ := exists_affine_coordinates_of_closed_polygon_corner P i
  obtain ⟨ε, hε, hCorner⟩ := closed_polygon_exposed_corner_has_interior_quadrant P i L hExpose e hO hA hB
  let U := e '' inside P.carrier
  let V := (Finset.univ : Finset (ZMod (m + 3))).image (e ∘ P.vertex)
  let E (j : ZMod (m + 3)) := segment ℝ (e (P.vertex j)) (e (P.vertex (j + 1)))
  have hSep := jordan_curve_theorem P.isJordanCurve_carrier
  have hU : IsOpen U := e.toHomeomorph.isOpenMap _ hSep.isOpen_inside
  have hFront : frontier U = e '' P.carrier := by
    change frontier (e.toHomeomorph '' inside P.carrier) = _
    rw [← e.toHomeomorph.image_frontier, hSep.frontier_inside]
    rfl
  have hEdge (j : ZMod (m + 3)) : e '' P.edge j = E j :=
    image_segment ℝ e.toAffineEquiv.toAffineMap _ _
  have hDisj (S : Set (ℝ × ℝ)) (hE : ∀ j, Disjoint S (E j)) : Disjoint S (frontier U) := by
    rw [hFront]
    apply disjoint_left.mpr
    rintro _ hx ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hE j) hx (hEdge j ▸ mem_image_of_mem e hj)
  have hBack (j k : ZMod (m + 3))
      (h : openSegment ℝ (e (P.vertex j)) (e (P.vertex k)) ⊆ U) :
      openSegment ℝ (P.vertex j) (P.vertex k) ⊆ inside P.carrier := by
    intro z hz
    have hh : e z ∈ U := h ((image_openSegment ℝ e.toAffineEquiv.toAffineMap _ _) ▸ mem_image_of_mem e hz)
    obtain ⟨w, hw, he⟩ := hh
    exact e.injective he ▸ hw
  let W := {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 ≤ 1}
  have hSide := closed_polygon_normalized_corner_edge_avoidance P i e hO hA hB
  have hVert (j : ZMod (m + 3)) : e (P.vertex j) ∈ V :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  by_cases hSome : ∃ w ∈ V, w ∈ W
  · obtain ⟨w, hw, hw₁, hw₂, _, hAway⟩ :=
      exists_clean_diagonal_to_nearest_vertex_including_base V (e ∘ P.vertex)
        (fun j => e (P.vertex (j + 1))) hVert (fun j => hVert (j + 1)) hSome hSide
    obtain ⟨j, _, hJ⟩ := Finset.mem_image.mp hw
    change e (P.vertex j) = w at hJ
    have hNe : j ≠ i := fun he => by
      rw [← hJ, he, hO] at hw₁
      exact lt_irrefl _ hw₁
    have hNA : j ≠ i - 1 := fun he => by
      rw [← hJ, he, hA] at hw₂
      exact lt_irrefl _ hw₂
    have hNB : j ≠ i + 1 := fun he => by
      rw [← hJ, he, hB] at hw₁
      exact lt_irrefl _ hw₁
    have hInside := open_corner_diagonal_subset_polygon_interior U hU hε hCorner w hw₁ hw₂
      (hDisj (openSegment ℝ 0 w) hAway)
    exact ⟨i, j, hNe, hNA, hNB, hBack i j (by rwa [hO, hJ])⟩
  · have hNo (j : ZMod (m + 3)) : e (P.vertex j) ∉ W :=
      fun h => hSome ⟨e (P.vertex j), hVert j, h⟩
    have hTri (j : ZMod (m + 3)) :
        Disjoint (E j) {x : ℝ × ℝ | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1} := by
      rcases hSide j with hAxis | hZ
      · exact disjoint_left.mpr fun x hx hT => (hAxis hx).elim hT.1.ne' hT.2.1.ne'
      · exact disjoint_segment_open_ear_triangle 1 _ _
          (fun h => hNo j ⟨h.1, h.2.1, h.2.2.le⟩)
          (fun h => hNo (j + 1) ⟨h.1, h.2.1, h.2.2.le⟩) hZ
    have hEdgeVertex (j k : ZMod (m + 3)) (hk : e (P.vertex k) ∈ E j) :
        k = j ∨ k = j + 1 := by
      by_cases he : k = j
      · exact Or.inl he
      have hkEdge : P.vertex k ∈ P.edge j := by
        obtain ⟨z, hz, hZ⟩ := (hEdge j).symm ▸ hk
        exact e.injective hZ ▸ hz
      have hM := P.edges_meet j k (fun h => he h.symm)
        ⟨hkEdge, ClosedPolygon.vertex_mem_edge (P := P) (i := k)⟩
      exact hM.elim (fun h => Or.inl (P.vertex_inj h)) (fun h => Or.inr (P.vertex_inj h))
    have hPred : i + 1 ≠ i - 1 := fun h =>
      PrePolygon.two_ne_zero' (m := m) (by linear_combination h)
    have hThree : (3 : ZMod (m + 3)) ≠ 0 := by
      intro h
      have hDvd := (ZMod.natCast_eq_zero_iff 3 (m + 3)).mp (by exact_mod_cast h)
      have := Nat.le_of_dvd (show 0 < 3 by decide) hDvd
      omega
    have hPredPred : i + 1 ≠ (i - 1) - 1 := fun h => hThree (by linear_combination h)
    have hPredSucc : i + 1 ≠ (i - 1) + 1 := by
      rw [sub_add_cancel]
      exact ClosedPolygon.succ_ne_self i
    let B : Set (ℝ × ℝ) := openSegment ℝ ((1 : ℝ), 0) (0, 1)
    have hNotOn (j : ZMod (m + 3)) : e (P.vertex j) ∉ B := by
      intro hj
      obtain ⟨hFirst, hSecond, hSum⟩ := normalized_open_base_coords hj
      exact hNo j ⟨hFirst.1, hSecond, hSum.le⟩
    have hBAway (j : ZMod (m + 3)) : Disjoint B (E j) := by
      let p := e (P.vertex j)
      let q := e (P.vertex (j + 1))
      have hP : p.1 + p.2 = 1 ∨ p.1 + p.2 ≠ 1 := Classical.em _
      have hQ : q.1 + q.2 = 1 ∨ q.1 + q.2 ≠ 1 := Classical.em _
      rcases hP with hP | hP
      · rcases hQ with hQ | hQ
        · apply disjoint_left.mpr
          intro x hxB hxE
          have hNP : p.1 ∉ Ioo (0 : ℝ) 1 := fun h =>
            hNo j ⟨h.1, by linarith [h.2], hP.le⟩
          have hNQ : q.1 ∉ Ioo (0 : ℝ) 1 := fun h =>
            hNo (j + 1) ⟨h.1, by linarith [h.2], hQ.le⟩
          obtain ⟨hAB, hBB⟩ := normalized_ear_base_endpoints_of_collinear_intersection p q hP hQ
            hNP hNQ x hxE (normalized_open_base_coords hxB).1
          have hA' : e (P.vertex (i - 1)) ∈ E j := hA.symm ▸ hAB
          have hB' : e (P.vertex (i + 1)) ∈ E j := hB.symm ▸ hBB
          rcases hEdgeVertex j (i - 1) hA' with hJa | hJa <;>
            rcases hEdgeVertex j (i + 1) hB' with hJb | hJb
          · exact hPred (hJb.trans hJa.symm)
          · exact hPredSucc (hJb.trans (congrArg (· + 1) hJa.symm))
          · rw [← hJb] at hJa
            exact hPredPred (eq_sub_of_add_eq hJa.symm)
          · exact hPred (hJb.trans hJa.symm)
        · exact (disjoint_segment_open_ear_base p q (hTri j) (hNotOn j) (hNotOn (j + 1)) (Or.inr hQ)).symm
      · exact (disjoint_segment_open_ear_base p q (hTri j) (hNotOn j) (hNotOn (j + 1)) (Or.inl hP)).symm
    have hInside := open_ear_base_subset_polygon_interior U hU hε hCorner
      (hDisj _ fun j => (hTri j).symm) (hDisj B hBAway)
    refine ⟨i - 1, i + 1, hPred, hPredPred, hPredSucc, hBack _ _ ?_⟩
    rwa [hA, hB]

end WP.Spectral.RelativeGeodesic

end
