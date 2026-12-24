import Math.Geometry.HyperbolicModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingCoordinates
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.Topology.PlanarHorizontalCrosscut
import Vendor.PlanarJordan.Schoenflies.CrosscutCells

/-! Genuine compact Jordan caps, their original convex carriers and the protected actual curves. -/


/-! A bounded complementary region stays in the original convex domain. -/

noncomputable section
set_option autoImplicit false

open Bornology Metric Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem exists_unbounded_ray_outside_convex {U : Set Plane} {p : Plane}
    (hU : Convex ℝ U) (hUNE : U.Nonempty) (hn : p ∉ U) :
    ∃ ray : Set Plane, IsPreconnected ray ∧ p ∈ ray ∧ ray ⊆ Uᶜ ∧ ¬ IsBounded ray := by
  obtain ⟨q, hq⟩ := hUNE
  let d := p - q
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hn (h.symm ▸ hq))
  let R (t : ℝ) : Plane := p + t • d
  let ray := R '' Ici (0 : ℝ)
  have hR (t : ℝ) (ht : 0 ≤ t) : R t ∉ U := by
    intro hRt
    have ht1 : 0 < t + 1 := by linarith
    let a := t / (t + 1)
    let b := 1 / (t + 1)
    have ha : 0 ≤ a := div_nonneg ht ht1.le
    have hb : 0 ≤ b := div_nonneg zero_le_one ht1.le
    have hSum : a + b = 1 := by
      dsimp [a, b]
      field_simp [ht1.ne']
    have hCoeff₁ : a - b * t = 0 := by
      dsimp [a, b]
      field_simp [ht1.ne']
      ring
    have hCoeff₂ : b + b * t = 1 := by dsimp [b]; field_simp [ht1.ne'] <;> ring
    have hEq : a • q + b • R t = p := by
      change a • q + b • (p + t • (p - q)) = p
      calc
        _ = (a - b * t) • q + (b + b * t) • p := by module
        _ = p := by rw [hCoeff₁, hCoeff₂, zero_smul, one_smul, zero_add]
    exact hn (hEq ▸ hU hq hRt ha hb hSum)
  have hRaySubset : ray ⊆ Uᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hR t ht
  have hRContinuous : Continuous R := continuous_const.add (continuous_id.smul continuous_const)
  have hConnected : IsPreconnected ray := (convex_Ici (0 : ℝ)).isPreconnected.image
    R hRContinuous.continuousOn
  have hpRay : p ∈ ray := ⟨0, mem_Ici.mpr le_rfl, by simp [R]⟩
  refine ⟨ray, hConnected, hpRay, hRaySubset, ?_⟩
  intro hBound
  obtain ⟨r, hr⟩ := hBound.subset_ball p
  have hNorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t := (|r| + 1) / ‖d‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hNorm.le
  have hPoint : R t ∈ ball p r := hr ⟨t, ht, rfl⟩
  rw [mem_ball, dist_eq_norm] at hPoint
  have hDist : ‖R t - p‖ = |r| + 1 := by
    change ‖p + t • d - p‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hNorm.ne'
  exact (not_lt_of_ge ((le_abs_self r).trans (by linarith))) (hDist ▸ hPoint)

/-- If a carrier is contained in a convex plane domain, its bounded
complementary components lie in that same domain. -/
theorem inside_subset_of_convex_superset {C U : Set Plane}
    (hU : Convex ℝ U) (hUNE : U.Nonempty) (hCU : C ⊆ U) : inside C ⊆ U := by
  intro p hp
  by_contra hn
  obtain ⟨ray, hConn, hMem, hSub, hUnbounded⟩ := exists_unbounded_ray_outside_convex hU hUNE hn
  exact hUnbounded (hp.2.subset (hConn.subset_connectedComponentIn hMem (hSub.trans (compl_subset_compl.mpr hCU))))

/-- The whole compact region stays in a prescribed convex set whenever
its frontier does. This applies to the open physical cut interior. -/
theorem compact_subset_convex_of_frontier_subset {K U : Set Plane}
    (hK : IsCompact K) (hU : Convex ℝ U) (hUNE : U.Nonempty) (hF : frontier K ⊆ U) :
    K ⊆ U := by
  intro p hp
  by_cases hFront : p ∈ frontier K
  · exact hF hFront
  have hSide : connectedComponentIn (frontier K)ᶜ p ⊆ K := by
    have hDisj : Disjoint (interior K) Kᶜ :=
      disjoint_left.mpr fun _ hi ho => ho (interior_subset hi)
    have hCover : connectedComponentIn (frontier K)ᶜ p ⊆ interior K ∪ Kᶜ := by
      intro x hx
      have hOutside : x ∉ frontier K := connectedComponentIn_subset _ _ hx
      by_cases hxK : x ∈ K
      · exact Or.inl (by
          by_contra hxi
          exact hOutside ⟨subset_closure hxK, hxi⟩)
      · exact Or.inr hxK
    obtain hIn | hOut := isPreconnected_connectedComponentIn.subset_or_subset
      isOpen_interior hK.isClosed.isOpen_compl hDisj hCover
    · exact hIn.trans interior_subset
    · exact False.elim (hOut (mem_connectedComponentIn hFront) hp)
  exact inside_subset_of_convex_superset hU hUNE hF ⟨hFront, hK.isBounded.subset hSide⟩


end WP.Spectral.RelativeGeodesic

end


/-! A return arc and its translate cannot have interleaving feet along
the same rendered rail while remaining disjoint on the same side. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology Schoenflies
open WP.Topology.PlanarHorizontalCrosscut

namespace WP.Spectral.RelativeGeodesic

private def verticalLinear : ℝ →ₗ[ℝ] Plane where
  toFun t := Plane.mk 0 t
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' a b := by ext i; fin_cases i <;> simp

private theorem strict_height_of_open_subset_nonnegative {U : Set Plane}
    (hOpen : IsOpen U) (hHalf : U ⊆ {p : Plane | 0 ≤ p 1})
    {x : Plane} (hx : x ∈ U) : 0 < x 1 := by
  by_contra! h
  have hx₁ : x 1 = 0 := le_antisymm h (hHalf hx)
  let down (t : ℝ) := x - verticalLinear t
  have hDown : Continuous down :=
    continuous_const.sub verticalLinear.continuous_of_finiteDimensional
  have h0 : down 0 = x := by simp only [down, map_zero, sub_zero]
  have hN : down ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hOpen.preimage hDown).mem_nhds (by
    change down 0 ∈ U
    rwa [h0])
  obtain ⟨t, ht, hU⟩ := (exists_points_left_right_in_nhds
    (show (-1 : ℝ) < 0 by norm_num) zero_lt_one hN).2
  have hNeg := hHalf hU
  change 0 ≤ down t 1 at hNeg
  rw [show down t 1 = x 1 - t from rfl, hx₁, zero_sub, le_neg] at hNeg
  linarith [ht.1]

/-- A second arc with alternating feet on the rail must meet the first
proper arc in the common open side. This uses Jordan separation for the
actual first arm and its straight rail segment. -/
theorem exists_intersection_of_interleaved_halfPlane_arcs
    {a c b d : ℝ} (hac : a < c) (hcb : c < b) (hbd : b < d)
    (A : Set Plane) (hA : IsArcBetween A (Plane.mk a 0) (Plane.mk b 0))
    (hSideA : ∀ x ∈ A, x ≠ Plane.mk a 0 → x ≠ Plane.mk b 0 → 0 < x 1)
    (q : ℝ → Plane) (hq : Continuous q) {l r : ℝ} (hlr : l < r)
    (hStart : q l = Plane.mk c 0) (hEnd : q r = Plane.mk d 0)
    (hSideQ : ∀ t ∈ Ioo l r, 0 < q t 1) :
    ∃ t ∈ Ioo l r, q t ∈ A := by
  let rail := (fun t => Plane.mk t 0) '' Icc a b
  let J := A ∪ rail
  have hab := hac.trans hcb
  have hmk (s t : ℝ) (h : s ≠ t) : Plane.mk s 0 ≠ Plane.mk t 0 :=
    fun e => h (congrArg (fun x : Plane => x 0) e)
  have hRailArc : IsArcBetween rail (Plane.mk a 0) (Plane.mk b 0) := by
    change IsArcBetween ((fun t => Plane.mk t 0) '' Icc a b) (Plane.mk a 0) (Plane.mk b 0)
    rw [← horizontal_segment a b hab.le]
    exact isArcBetween_segment (hmk a b hab.ne)
  have hRailZero (x : Plane) (hx : x ∈ rail) : x 1 = 0 := by
    obtain ⟨t, _, rfl⟩ := hx
    rfl
  have hJoin : IsJordanCurve J :=
    isJordanCurve_union hA hRailArc fun x hx hRail => by
      by_contra h
      have he : x ≠ Plane.mk a 0 ∧ x ≠ Plane.mk b 0 := by simpa using h
      exact (hSideA x hx he.1 he.2).ne' (hRailZero x hRail)
  have hSep := jordan_curve_theorem hJoin
  have hConv : Convex ℝ {x : Plane | 0 ≤ x 1} := by
    intro x hx y hy u v hu hv _
    change 0 ≤ (u • x + v • y) 1
    rw [Plane.smul_add_apply]
    exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
  have hJHalf : J ⊆ {x : Plane | 0 ≤ x 1} := by
    rintro x (hx | hx)
    · by_cases hxa : x = Plane.mk a 0
      · simp [hxa]
      by_cases hxb : x = Plane.mk b 0
      · simp [hxb]
      exact (hSideA x hx hxa hxb).le
    · simp [hRailZero x hx]
  have hSideInside : ∀ x ∈ inside J, 0 < x 1 :=
    fun x hx => strict_height_of_open_subset_nonnegative hSep.isOpen_inside
      (inside_subset_of_convex_superset hConv ⟨0, by simp⟩ hJHalf) hx
  have hcNotA : Plane.mk c 0 ∉ A := by
    intro hcA
    exact (hSideA _ hcA (hmk c a hac.ne') (hmk c b hcb.ne)).false
  obtain ⟨ε, hε, hBallA⟩ := Metric.mem_nhds_iff.mp
    (hA.isArc.isClosed.isOpen_compl.mem_nhds hcNotA)
  let D := ball (Plane.mk c 0) ε ∩ {x : Plane | 0 < x 1}
  have hConvD : Convex ℝ D := by
    apply (convex_ball _ _).inter
    intro x hx y hy u v hu hv hSum
    change 0 < (u • x + v • y) 1
    rw [Plane.smul_add_apply]
    rcases hu.eq_or_lt with he | ht
    · have hv₁ : v = 1 := by linarith
      simpa [← he, hv₁] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ht hx) (mul_nonneg hv (le_of_lt hy))
  have hDOff : D ⊆ Jᶜ := by
    rintro x ⟨hxBall, hxHigh⟩ (hx | hx)
    · exact hBallA hxBall hx
    · exact (show 0 < x 1 from hxHigh).ne' (hRailZero x hx)
  have hcJ : Plane.mk c 0 ∈ J := Or.inr ⟨c, ⟨hac.le, hcb.le⟩, rfl⟩
  have hcCl : Plane.mk c 0 ∈ closure (inside J) :=
    (IsRegionOf.inside J).subset_closure hSep hcJ
  have hcBall : ball (Plane.mk c 0) ε ∈ 𝓝 (Plane.mk c 0) := Metric.ball_mem_nhds _ hε
  obtain ⟨x, hxBall, hxIn⟩ := mem_closure_iff_nhds.mp hcCl _ hcBall
  have hxD : x ∈ D := ⟨hxBall, hSideInside x hxIn⟩
  have hDCover : D ⊆ inside J ∪ outside J := by
    rw [inside_union_outside]
    exact hDOff
  have hDIn : D ⊆ inside J := hConvD.isPreconnected.subset_left_of_subset_union
    hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hDCover ⟨x, hxD, hxIn⟩
  have hQBall : q ⁻¹' ball (Plane.mk c 0) ε ∈ 𝓝 l :=
    (isOpen_ball.preimage hq).mem_nhds (by
      change q l ∈ ball (Plane.mk c 0) ε
      rw [hStart]
      exact mem_ball_self hε)
  obtain ⟨t, ht, htBall⟩ := (exists_points_left_right_in_nhds
    (show l - 1 < l by linarith) hlr hQBall).2
  have htIn : q t ∈ inside J := hDIn ⟨htBall, hSideQ t ht⟩
  have hEndZero : q r 1 = 0 := by rw [hEnd]; rfl
  have hEndOutside : q r ∉ inside J := fun hh => (hSideInside _ hh).ne' hEndZero
  have hEndNotJ : q r ∉ J := by
    rw [hEnd]
    rintro (hA' | hRail')
    · exact (hSideA _ hA' (hmk d a (hab.trans hbd).ne') (hmk d b hbd.ne')).false
    · obtain ⟨u, hu, he⟩ := hRail'
      have : u = d := congrArg (fun x : Plane => x 0) he
      exact hbd.not_ge (this ▸ hu.2)
  obtain ⟨v, hv, hvFront, _⟩ := WP.Topology.PlanarFirstExit.exists_firstExit
    hSep.isOpen_inside hq ht.2.le htIn hEndOutside
  rw [hSep.frontier_inside] at hvFront
  have hvR : v < r := lt_of_le_of_ne hv.2 (fun h => hEndNotJ (h ▸ hvFront))
  have hvTime : v ∈ Ioo l r := ⟨ht.1.trans hv.1, hvR⟩
  have hvA : q v ∈ A := hvFront.resolve_right
    (fun hvRail => (hSideQ v hvTime).ne' (hRailZero _ hvRail))
  exact ⟨v, hvTime, hvA⟩


end WP.Spectral.RelativeGeodesic

end


/-! An original simple closed contour does not meet its other deck
lifts within a portion less than one full written parameter period. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Lifting the original unit-period parameter, projected equality of
two parameters can only identify an integer shift. -/
theorem exists_integer_shift_of_original_simple_projection_eq
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (γ : Γ) (hDeck : ∀ t, q (t + 1) = γ • q t)
    {s t : ℝ} (he : OrbitSurface.projection Γ (q s) = OrbitSurface.projection Γ (q t)) :
    ∃ n : ℤ, t = s + (n : ℝ) := by
  let proj := OrbitSurface.projection Γ ∘ q
  have hPer : Function.Periodic proj 1 := by
    intro u
    change OrbitSurface.projection Γ (q (u + 1)) = OrbitSurface.projection Γ (q u)
    rw [hDeck, OrbitSurface.projection_smul]
  have hReduce (u : ℝ) :
      ∃ (v : unitInterval) (n : ℤ), v ∈ Ico 0 1 ∧ u = v.val + (n : ℝ) := by
    let n : ℤ := ⌊u⌋
    let w : ℝ := u - (n : ℝ)
    have hw₀ : 0 ≤ w := sub_nonneg.mpr (Int.floor_le u)
    have hw₁ : w < 1 := sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one u)
    refine ⟨⟨w, ⟨hw₀, hw₁.le⟩⟩, n, ⟨hw₀, hw₁⟩, ?_⟩
    change u = u - (n : ℝ) + (n : ℝ)
    exact (sub_add_cancel u (n : ℝ)).symm
  obtain ⟨u, m, hu, hs⟩ := hReduce s
  obtain ⟨v, n, hv, ht⟩ := hReduce t
  have hSame : proj u.val = proj v.val := by
    have hShift (x : ℝ) (j : ℤ) : proj (x + (j : ℝ)) = proj x := by
      simpa only [mul_one] using (hPer.int_mul j) x
    change proj s = proj t at he
    rwa [hs, ht, hShift, hShift] at he
  have hMap : f.map u = f.map v := by
    change OrbitSurface.projection Γ (q u.val) = OrbitSurface.projection Γ (q v.val) at hSame
    rwa [hProj, hProj] at hSame
  have huv : u = v := hf hu hv hMap
  refine ⟨n - m, ?_⟩
  rw [hs, ht, huv, Int.cast_sub]
  ring

/-- The original projection is injective on a returned arc of length
less than one written period. That arc misses each nontrivial deck
translate of itself, including their endpoints upstairs. -/
theorem original_short_arc_projection_and_deck_disjointness
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (γ : Γ) (hDeck : ∀ t, q (t + 1) = γ • q t)
    {a b : ℝ} (hShort : b < a + 1) :
    InjOn (OrbitSurface.projection Γ ∘ q) (Icc a b) ∧
    InjOn (OrbitSurface.projection Γ) (q '' Icc a b) ∧
    ∀ δ : Γ, δ ≠ 1 → Disjoint (q '' Icc a b) ((fun z : ℍ => δ • z) '' (q '' Icc a b)) := by
  have hInj : InjOn (OrbitSurface.projection Γ ∘ q) (Icc a b) := by
    intro s hs t ht he
    obtain ⟨n, hn⟩ :=
      exists_integer_shift_of_original_simple_projection_eq f hf q hProj γ hDeck he
    have hnL : (-1 : ℝ) < (n : ℝ) := by linarith [hs.2, ht.1]
    have hnU : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
    have hnL' : (-1 : ℤ) < n := by exact_mod_cast hnL
    have hnU' : n < 1 := by exact_mod_cast hnU
    have hn₀ : n = 0 := by omega
    simpa only [hn₀, Int.cast_zero, add_zero] using hn.symm
  have hInjImage : InjOn (OrbitSurface.projection Γ) (q '' Icc a b) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
    exact congrArg q (hInj hs ht he)
  refine ⟨hInj, hInjImage, ?_⟩
  intro δ hδ
  apply disjoint_left.mpr
  rintro x hx ⟨y, hy, rfl⟩
  have hyδ : δ • y = y := hInjImage hx hy (OrbitSurface.projection_smul Γ δ y)
  exact hδ (IsCancelSMul.eq_one_of_smul hyδ)

/-- The no-deck-intersection statement bounds the rail span by one
period. The equality case is already excluded by simple projection of
the original arc endpoints. -/
theorem short_rail_span_of_disjoint_translate
    {a b P l r : ℝ} (hP : 0 < P) (hlr : l < r)
    (q : ℝ → Plane) (hq : Continuous q)
    (hStart : q l = Plane.mk a 0) (hEnd : q r = Plane.mk b 0)
    (hArc : IsArcBetween (q '' Icc l r) (Plane.mk a 0) (Plane.mk b 0))
    (hSide : ∀ t ∈ Ioo l r, 0 < q t 1)
    (hDisjoint : Disjoint (q '' Icc l r)
      ((fun x : Plane => x + Plane.mk P 0) '' (q '' Icc l r)))
    (hEnds : a + P ≠ b) :
    b < a + P := by
  by_contra! h
  have hStrict : a + P < b := lt_of_le_of_ne h hEnds
  let p (t : ℝ) := q t + Plane.mk P 0
  have hPcontinuous : Continuous p := hq.add continuous_const
  have hTranslate (s : ℝ) : Plane.mk s 0 + Plane.mk P 0 = Plane.mk (s + P) 0 := by
    ext i
    fin_cases i <;> simp
  have hL : p l = Plane.mk (a + P) 0 := by
    change q l + Plane.mk P 0 = _
    rw [hStart, hTranslate]
  have hR : p r = Plane.mk (b + P) 0 := by
    change q r + Plane.mk P 0 = _
    rw [hEnd, hTranslate]
  have hPA (z : Plane) (hz : z ∈ q '' Icc l r)
      (hl : z ≠ Plane.mk a 0) (hr : z ≠ Plane.mk b 0) : 0 < z 1 := by
    obtain ⟨t, ht, rfl⟩ := hz
    have htl : l < t := lt_of_le_of_ne ht.1 (fun h' => hl (h' ▸ hStart))
    have htr : t < r := lt_of_le_of_ne ht.2 (fun h' => hr (h' ▸ hEnd))
    exact hSide t ⟨htl, htr⟩
  have hPSide (t : ℝ) (ht : t ∈ Ioo l r) : 0 < p t 1 := by
    change 0 < q t 1 + 0
    simpa only [add_zero] using hSide t ht
  obtain ⟨t, ht, hIn⟩ := exists_intersection_of_interleaved_halfPlane_arcs
    (lt_add_of_pos_right a hP) hStrict (lt_add_of_pos_right b hP)
    (q '' Icc l r) hArc hPA p hPcontinuous hlr hL hR hPSide
  exact disjoint_left.mp hDisjoint hIn
    ⟨q t, mem_image_of_mem q (Ioo_subset_Icc_self ht), rfl⟩


end WP.Spectral.RelativeGeodesic

end


/-! A closed curve with a nontrivial based class cannot lie in a simply
connected bigon. -/

noncomputable section
set_option autoImplicit false

open Set WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

private theorem basedClass_eq_one_of_trace_subset_simplyConnected
    {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsSimplyConnected K) (f : ClosedLoop X) (hSub : f.trace ⊆ K) :
    basedClass f = 1 := by
  let fK : ClosedLoop K :=
    { map := ⟨fun t => ⟨f.map t, hSub (mem_range_self t)⟩,
        f.map.continuous.subtype_mk _⟩
      closed := Subtype.ext f.closed }
  letI : SimplyConnectedSpace K := hK.simplyConnectedSpace
  let g : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hEq : mapLoop g fK = f := mapLoop_eq_of_pointwise fK g f (fun _ => rfl)
  have hNull : basedClass (mapLoop g fK) = 1 := by
    rw [← basedClass_map]
    have h : basedClass fK = 1 := Subsingleton.elim _ _
    rw [h, map_one]
    rfl
  exact hEq ▸ hNull

/-- Once the marked lifted bigon's boundary avoids an already positioned
non-null curve, the entire projected closed bigon avoids the curve. -/
theorem disjoint_essential_trace_of_disjoint_simplyConnected_frontier
    {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClosed K) (hSC : IsSimplyConnected K)
    (f : ClosedLoop X) (hEssential : basedClass f ≠ 1)
    (hBoundary : Disjoint f.trace (frontier K)) :
    Disjoint f.trace K := by
  have hPre : IsPreconnected f.trace := isPreconnected_range f.map.continuous
  have hSet : f.trace ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hh : x ∈ K
    · left
      by_contra hi
      exact disjoint_left.mp hBoundary hx ⟨subset_closure hh, hi⟩
    · exact Or.inr hh
  have hDis : Disjoint (interior K) Kᶜ :=
    disjoint_left.mpr (fun _ hi hn => hn (interior_subset hi))
  obtain hInterior | hOutside := hPre.subset_or_subset isOpen_interior hK.isOpen_compl hDis hSet
  · exact False.elim (hEssential
      (basedClass_eq_one_of_trace_subset_simplyConnected hSC f (hInterior.trans interior_subset)))
  · exact disjoint_left.mpr (fun _ hx hIn => hOutside hx hIn)


end WP.Spectral.RelativeGeodesic

end


/-! The original quotient projection preserves the closed bigon needed to
fix already positioned essential contours. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

/-- A compact lifted Jordan carrier with injective projection is a simply
connected closed disk in the actual orbit surface. Non-null contours
avoiding its projected boundary avoid the whole projected carrier. -/
theorem disjoint_essential_trace_projected_bigon
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : ℂ ≃ₜ ℍ) (f : ClosedLoop (OrbitSurface Γ)) (hEssential : basedClass f ≠ 1)
    (hInj : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1))
    (hBoundary : Disjoint f.trace (OrbitSurface.projection Γ '' frontier (e '' closedBall (0 : ℂ) 1))) :
    Disjoint f.trace (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) := by
  let P := OrbitSurface.projection Γ
  let K := e '' closedBall (0 : ℂ) 1
  let D := P '' K
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let q : K → OrbitSurface Γ := fun x => P x.val
  have hq : Continuous q := (OrbitSurface.continuous_projection Γ).comp continuous_subtype_val
  have hqInj : Function.Injective q := fun x y h =>
    Subtype.ext (hInj x.property y.property h)
  have hRange : range q = D := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let d : K ≃ₜ D :=
    ((hq.isClosedEmbedding hqInj).toIsEmbedding.toHomeomorph).trans (Homeomorph.setCongr hRange)
  let h : closedBall (0 : ℂ) 1 ≃ₜ D := (e.image (closedBall (0 : ℂ) 1)).trans d
  letI : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hSC : IsSimplyConnected D := h.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  have hClosed : IsClosed D := (hK.image (OrbitSurface.continuous_projection Γ)).isClosed
  have hOpen : IsOpenMap P := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  have hFront : frontier D ⊆ P '' frontier K := by
    intro y hy
    have hyImg : y ∈ D := hClosed.closure_eq ▸ hy.1
    obtain ⟨x, hx, rfl⟩ := hyImg
    refine ⟨x, ⟨subset_closure hx, ?_⟩, rfl⟩
    intro hi
    exact hy.2 (interior_maximal (image_mono interior_subset) (hOpen _ isOpen_interior)
      (mem_image_of_mem P hi))
  exact disjoint_essential_trace_of_disjoint_simplyConnected_frontier hClosed hSC f
    hEssential (hBoundary.mono_right hFront)


end WP.Spectral.RelativeGeodesic

end


/-! The lifted compact region remains in the actual open cut component. -/

noncomputable section
set_option autoImplicit false

open Metric Set Schoenflies
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel FiniteCut ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Spectral.RelativeGeodesic

/-- A compact lifted bigon with boundary in an actual open cut component
lies entirely in that original component. -/
theorem compact_region_subset_actual_cutComponent
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (K : Set ℍ) (hK : IsCompact K) (hFront : frontier K ⊆ cutComponent Δ F z) :
    K ⊆ cutComponent Δ F z := by
  let toPlane : ℂ ≃L[ℝ] Plane := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let q : ℍ → Plane := toPlane ∘ klein
  have hqInj : Function.Injective q := toPlane.injective.comp klein_injective
  have hqContinuous : Continuous q := toPlane.continuous.comp continuous_klein
  have hqOpen : IsOpenMap q := toPlane.toHomeomorph.isOpenMap.comp klein_chart_openEmbedding.isOpenMap
  have hFrontPreimage : q ⁻¹' frontier (q '' K) = frontier K := by
    rw [hqOpen.preimage_frontier_eq_frontier_preimage hqContinuous, preimage_image_eq _ hqInj]
  have hComp : IsCompact (q '' K) := hK.image hqContinuous
  have hSource : Convex ℝ (q '' cutComponent Δ F z) := by
    rw [show q '' cutComponent Δ F z = toPlane '' (klein '' cutComponent Δ F z) from
      image_comp _ _ _]
    exact (component_klein_convex Δ F z).linear_image (toPlane : ℂ →ₗ[ℝ] Plane)
  have hBoundary : frontier (q '' K) ⊆ q '' cutComponent Δ F z := by
    intro w hw
    have hwK := hComp.isClosed.closure_eq.subset (frontier_subset_closure hw)
    obtain ⟨p, _, rfl⟩ := hwK
    have hp : p ∈ frontier K := hFrontPreimage ▸ (show p ∈ q ⁻¹' frontier (q '' K) from hw)
    exact ⟨p, hFront hp, rfl⟩
  have hIn := compact_subset_convex_of_frontier_subset hComp hSource
    (show (q '' cutComponent Δ F z).Nonempty from ⟨q z, z, mem_cutComponent Δ F z hz, rfl⟩) hBoundary
  intro p hp
  obtain ⟨v, hv, heq⟩ := hIn ⟨p, hp, rfl⟩
  exact hqInj heq ▸ hv


end WP.Spectral.RelativeGeodesic

end


/-! A genuine injective sheet for a lifted Jordan bigon, with its support
inside the original cut and away from previously positioned curves. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- From the original lifted boundary alone, obtain a compact Jordan
carrier and the open projection-injective sheet required by the original
compact cut graph slide. The chart avoids every previously placed non-null
contour that avoids the projected boundary. -/
theorem exists_actual_cut_bigon_chart {ι : Type*} [Finite ι]
    (g : ClosedLoop ℍ) (hg : g.Simple)
    (hCut : g.trace ⊆ cutComponent Δ F z) (hInj : InjOn π g.trace)
    (f : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (f i) ≠ 1)
    (hAvoid : ∀ i, Disjoint (f i).trace (π '' g.trace)) :
    ∃ (e : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
      frontier (e '' closedBall (0 : ℂ) 1) = g.trace ∧
      e '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
      Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
      ∀ i, Disjoint (f i).trace (π '' Ω) := by
  obtain ⟨e, he, heInj⟩ := WP.V5.Local.ConformalWitness.OrdinaryNullJordan.exists_injective_projected_jordan_carrier
    g hg hInj
  let K := e '' closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have hKSub : K ⊆ cutComponent Δ F z :=
    compact_region_subset_actual_cutComponent Δ F z hz K hK (he.symm ▸ hCut)
  let S := ⋃ i, (f i).trace
  have hS : IsClosed S := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (f i).map.continuous).isClosed
  have hDis : Disjoint (π '' K) S := by
    refine disjoint_left.mpr ?_
    intro x hx hxs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxs
    exact disjoint_left.mp (disjoint_essential_trace_projected_bigon Γ e (f i) (hNonNull i)
      heInj (he.symm ▸ hAvoid i)) hi hx
  obtain ⟨V, hV, hKV, hVInj⟩ := exists_open_projection_injOn_of_compact Γ K hK heInj
  let Ω := (V ∩ cutComponent Δ F z) ∩ π ⁻¹' Sᶜ
  have hComponent : IsOpen (cutComponent Δ F z) := cutComponent_open Δ F z
  have hΩ : IsOpen Ω := (hV.inter hComponent).inter
    (hS.isOpen_compl.preimage (OrbitSurface.continuous_projection Γ))
  have hKΩ : K ⊆ Ω := by
    intro x hx
    exact ⟨⟨hKV hx, hKSub hx⟩,
      disjoint_left.mp hDis (mem_image_of_mem _ hx)⟩
  have hΩSub : Ω ⊆ cutComponent Δ F z := fun _ h => h.1.2
  have hΩInside : π '' Ω ⊆ interior (imageDomain Γ C) := by
    have hΩInterior : Ω ⊆ interior C := by
      rw [pieceDomain_interior_eq_component Δ F z hz]
      exact hΩSub
    exact interior_maximal (image_mono (hΩInterior.trans interior_subset))
      ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hΩ)
  refine ⟨e, Ω, he, hKΩ, hΩ, hVInj.mono (fun _ h => h.1.1), hΩSub, hΩInside, ?_⟩
  intro i
  refine disjoint_left.mpr ?_
  rintro x hx ⟨y, hy, rfl⟩
  exact hy.2 (mem_iUnion.mpr ⟨i, hx⟩)


end WP.Spectral.RelativeGeodesic

end


/-! The original two lifted arcs bound a simple loop in their common
ambient coordinate plane. -/

noncomputable section
set_option autoImplicit false

open Set Schoenflies
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- Join the two given arcs along their common endpoints, retaining their
actual union as the trace. -/
theorem exists_simple_closedLoop_of_two_arcs
    {X : Type*} [TopologicalSpace X] (c : X ≃ₜ Plane)
    (A B : Set X) (p q : X)
    (hA : IsArcBetween (c '' A) (c p) (c q))
    (hB : IsArcBetween (c '' B) (c p) (c q))
    (hMeet : ∀ x ∈ A, x ∈ B → x = p ∨ x = q) :
    ∃ g : ClosedLoop X, g.Simple ∧ g.trace = A ∪ B := by
  have hJordan : IsJordanCurve (c '' (A ∪ B)) := by
    rw [image_union]
    apply isJordanCurve_union hA hB
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have h := c.injective he
    subst b
    obtain (rfl | rfl) := hMeet a ha hb
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨u, hu, hRange⟩ := hJordan
  let g : ClosedLoop X :=
    { map := ⟨fun t => c.symm (u t.val),
        c.symm.continuous.comp (continuousOn_iff_continuous_restrict.mp hu.continuousOn)⟩
      closed := congrArg c.symm hu.closes }
  refine ⟨g, ?_, ?_⟩
  · intro s hs t ht h
    apply Subtype.ext
    exact hu.injOn ⟨s.property.1, hs.2⟩ ⟨t.property.1, ht.2⟩ (c.symm.injective h)
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      have hImage : u t.val ∈ c '' (A ∪ B) := by
        rw [← hRange]
        exact ⟨t.val, t.property, rfl⟩
      obtain ⟨y, hy, hey⟩ := hImage
      change c.symm (u t.val) ∈ A ∪ B
      rw [← hey, c.symm_apply_apply]
      exact hy
    · intro hx
      have hImage : c x ∈ c '' (A ∪ B) := mem_image_of_mem c hx
      rw [← hRange] at hImage
      obtain ⟨t, ht, he⟩ := hImage
      refine ⟨⟨t, ht⟩, ?_⟩
      change c.symm (u t) = x
      rw [he, c.symm_apply_apply]

/-- The projected endpoints are the only possible identifications between
the two simple projected arms of the same lifted bigon. -/
theorem injOn_two_arc_union_of_projected_endpoints
    {X Y : Type*} (π : X → Y) {A B : Set X} {p q : X}
    (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hA : InjOn π A) (hB : InjOn π B)
    (hMeet : ∀ y ∈ π '' A, y ∈ π '' B → y = π p ∨ y = π q) :
    InjOn π (A ∪ B) := by
  have hAcross {x y : X} (hx : x ∈ A) (hy : y ∈ B) (he : π x = π y) : x = y := by
    have hInB : π x ∈ π '' B := he.symm ▸ mem_image_of_mem π hy
    obtain he' | he' := hMeet (π x) (mem_image_of_mem π hx) hInB
    · exact (hA hx hp.1 he').trans (hB hy hp.2 (he.symm.trans he')).symm
    · exact (hA hx hq.1 he').trans (hB hy hq.2 (he.symm.trans he')).symm
  intro x hx y hy he
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA hx hy he
  · exact hAcross hx hy he
  · exact (hAcross hy hx he.symm).symm
  · exact hB hx hy he


end WP.Spectral.RelativeGeodesic

end


/-! Construct the original cut sheet on the two lifted arms of a clean
return across a wall. -/

noncomputable section
set_option autoImplicit false

open Set Metric Schoenflies
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

private theorem arc_endpoints_mem_lifted_set
    (c : ℍ ≃ₜ Plane) {A : Set ℍ} {p q : ℍ}
    (hArc : IsArcBetween (c '' A) (c p) (c q)) : p ∈ A ∧ q ∈ A := by
  obtain ⟨u, _, _, hImg, h0, h1⟩ := hArc
  have hm0 : c p ∈ c '' A := hImg ▸ ⟨0, zero_mem_I, h0⟩
  have hm1 : c q ∈ c '' A := hImg ▸ ⟨1, one_mem_I, h1⟩
  obtain ⟨a, ha, he₁⟩ := hm0
  obtain ⟨b, hb, he₂⟩ := hm1
  exact ⟨c.injective he₁ ▸ ha, c.injective he₂ ▸ hb⟩

include hz in
/-- If two simple projected arms meet only at their common endpoints,
their lifted Jordan cap has an injective open sheet inside the original
cut. Every already positioned non-null contour disjoint from the two
projected arms is fixed by motions supported inside this sheet. -/
theorem exists_actual_cut_bigon_chart_of_two_arcs {ι : Type*} [Finite ι]
    (c : ℍ ≃ₜ Plane) (A B : Set ℍ) (p q : ℍ)
    (hA : IsArcBetween (c '' A) (c p) (c q))
    (hB : IsArcBetween (c '' B) (c p) (c q))
    (hInjA : InjOn π A) (hInjB : InjOn π B)
    (hProjectedMeet : ∀ y ∈ π '' A, y ∈ π '' B → y = π p ∨ y = π q)
    (hCut : A ∪ B ⊆ cutComponent Δ F z)
    (f : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (f i) ≠ 1)
    (hAvoid : ∀ i, Disjoint (f i).trace (π '' (A ∪ B))) :
    ∃ (e : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
      frontier (e '' closedBall (0 : ℂ) 1) = A ∪ B ∧
      e '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
      Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
      ∀ i, Disjoint (f i).trace (π '' Ω) := by
  have ha := arc_endpoints_mem_lifted_set c hA
  have hb := arc_endpoints_mem_lifted_set c hB
  have hInj := injOn_two_arc_union_of_projected_endpoints π ⟨ha.1, hb.1⟩ ⟨ha.2, hb.2⟩
    hInjA hInjB hProjectedMeet
  have hMeet (x : ℍ) (hxA : x ∈ A) (hxB : x ∈ B) : x = p ∨ x = q := by
    obtain h | h := hProjectedMeet (π x) (mem_image_of_mem _ hxA) (mem_image_of_mem _ hxB)
    · exact Or.inl (hInjA hxA ha.1 h)
    · exact Or.inr (hInjA hxA ha.2 h)
  obtain ⟨g, hg, hTrace⟩ := exists_simple_closedLoop_of_two_arcs c A B p q hA hB hMeet
  rw [← hTrace] at hInj hCut hAvoid ⊢
  exact exists_actual_cut_bigon_chart Δ F z hz g hg hCut hInj f hNonNull hAvoid


end WP.Spectral.RelativeGeodesic

end


section

/-! A noncompact closed connected set avoiding the frontier of a
compact region misses that region. -/

open Set Topology
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

/-- For a compact region in a Hausdorff space, a closed preconnected set
that avoids its frontier either misses the whole region or is compact. -/
theorem disjoint_compact_cap_of_noncompact_connected_set
    {X : Type*} [TopologicalSpace X] [T2Space X] {K M : Set X}
    (hK : IsCompact K) (hM : IsClosed M) (hConnected : IsPreconnected M)
    (hNotCompact : ¬ IsCompact M) (hAvoid : Disjoint M (frontier K)) :
    Disjoint M K := by
  have hCover : M ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra h
      exact disjoint_left.mp hAvoid hx ⟨subset_closure hxK, h⟩
    · exact Or.inr hxK
  have hDisjoint : Disjoint (interior K) Kᶜ :=
    disjoint_left.mpr (fun _ hi he => he (interior_subset hi))
  obtain hIn | hOut := hConnected.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
    hDisjoint hCover
  · exact False.elim (hNotCompact (hK.of_isClosed_subset hM (hIn.trans interior_subset)))
  · exact disjoint_left.mpr (fun _ hm hk => hOut hm hk)

end WP.Spectral.RelativeGeodesic

end
