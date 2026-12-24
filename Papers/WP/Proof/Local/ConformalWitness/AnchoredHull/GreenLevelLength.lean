import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenRegularCoordinates
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact physical level-set length is finite on every compact positive
regular Green level, independently of the flux normalisation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- An original regular level is covered near a point by a Lipschitz arc
in the true upper-half-plane metric. -/
theorem actual_plane_regular_level_local_arc
    (F : ℂ → ℝ) (z : ℍ) (t : ℝ) (hz : F (z : ℂ) = t)
    (hDiff : ContDiffAt ℝ 1 F (z : ℂ)) (hNZ : fderiv ℝ F (z : ℂ) ≠ 0) :
    ∃ (W : Set ℍ) (a b : ℝ) (f : ℝ → ℍ) (K : ℝ≥0),
      IsOpen W ∧ z ∈ W ∧ LipschitzOnWith K f (Icc a b) ∧
      W ∩ {w : ℍ | F (w : ℂ) = t} ⊆ f '' Icc a b := by
  obtain ⟨e, he, hFirst, hInv⟩ := exists_real_regular_level_chart F z hDiff hNZ
  have hFt : (e (z : ℂ)).1 = t := (hFirst _).trans hz
  let s := (e (z : ℂ)).2
  let c := z.im / 2
  have hc : 0 < c := half_pos z.im_pos
  obtain ⟨κ, A, hA, hκ⟩ := hInv.exists_lipschitzOnWith
  have hYm : {w : ℝ × ℝ | c < (e.symm w).im} ∈ 𝓝 (e (z : ℂ)) := by
    have h : ContinuousAt (fun w : ℝ × ℝ => (e.symm w).im) (e (z : ℂ)) :=
      Complex.continuous_im.continuousAt.comp hInv.continuousAt
    apply h.preimage_mem_nhds
    apply isOpen_Ioi.mem_nhds
    rw [e.left_inv he]
    exact half_lt_self z.im_pos
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhds_iff.mp (inter_mem hA hYm)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hrε : r < ε := half_lt_self hε
  let J := Icc (s - r) (s + r)
  have hIn (a : ℝ) (ha : a ∈ J) : (t, a) ∈ A ∩ {w : ℝ × ℝ | c < (e.symm w).im} := by
    apply hN
    change dist (t, a) (e (z : ℂ)) < ε
    have he' : (t, s) = e (z : ℂ) := Prod.ext hFt.symm rfl
    rw [← he', Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have ha' : |a - s| ≤ r := abs_le.mpr ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
    exact ha'.trans_lt hrε
  let lift (a : ℝ) : ℍ :=
    if h : 0 < (e.symm (t, a)).im then ⟨e.symm (t, a), h⟩ else z
  have hL (a : ℝ) (ha : a ∈ J) : (lift a : ℂ) = e.symm (t, a) := by
    have hp : 0 < (e.symm (t, a)).im := hc.trans (hIn a ha).2
    simp only [lift, dite_eq_left hp]
  have hY (a : ℝ) (ha : a ∈ J) : c ≤ (lift a).im := by
    change c ≤ ((lift a : ℍ) : ℂ).im
    rw [hL a ha]
    exact (hIn a ha).2.le
  let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ * κ
  have hLip : LipschitzOnWith K lift J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hXY := hκ.dist_le_mul _ (hIn x hx).1 _ (hIn y hy).1
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hXY
    have he := hyperbolic_dist_le_euclidean_of_height c hc (lift x) (lift y) (hY x hx) (hY y hy)
    calc
      _ ≤ c⁻¹ * dist (e.symm (t, x)) (e.symm (t, y)) := by rwa [hL x hx, hL y hy] at he
      _ ≤ c⁻¹ * ((κ : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hXY (inv_nonneg.mpr hc.le)
      _ = (K : ℝ) * dist x y := by
        rw [show (K : ℝ) = c⁻¹ * (κ : ℝ) from rfl, mul_assoc]
  let E := e.source ∩ e ⁻¹' ball (e (z : ℂ)) r
  have hE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨hw, hBall⟩
    have hm := e.open_source.mem_nhds hw
    have hCont := e.continuousOn.continuousAt hm
    exact inter_mem hm (hCont.preimage_mem_nhds (isOpen_ball.mem_nhds hBall))
  let W : Set ℍ := UpperHalfPlane.coe ⁻¹' E
  refine ⟨W, s - r, s + r, lift, K, hE.preimage UpperHalfPlane.continuous_coe,
    ⟨he, mem_ball_self hr⟩, hLip, ?_⟩
  rintro w ⟨hw, hwt⟩
  obtain ⟨hws, hwb⟩ : (w : ℂ) ∈ e.source ∧ e (w : ℂ) ∈ ball (e (z : ℂ)) r := hw
  let a := (e (w : ℂ)).2
  have hB : dist a s < r := by
    change dist (e (w : ℂ)) (e (z : ℂ)) < r at hwb
    rw [Prod.dist_eq] at hwb
    exact (le_max_right _ _).trans_lt hwb
  have hAJ : a ∈ J := by
    have hAbs := abs_lt.mp (show |a - s| < r by rwa [← Real.dist_eq])
    exact ⟨by linarith only [hAbs.1], by linarith only [hAbs.2]⟩
  have hT₁ : (e (w : ℂ)).1 = t :=
    (hFirst _).trans hwt
  have hA₁ : (t, a) = e (w : ℂ) := Prod.ext hT₁.symm rfl
  have hId : lift a = w := by
    apply UpperHalfPlane.coe_injective
    rw [hL a hAJ, hA₁, e.left_inv hws]
  exact ⟨a, hAJ, hId⟩

/-- A genuine regular Green arc covers the local physical level in a
bounded real interval. The ambient metric on its image is the original
quotient metric. -/
theorem actual_green_regular_level_local_arc
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ) (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (t : ℝ) (hReg : GreenRegularLevel Γ U o u t)
    (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) (hQt : u q = t) :
    ∃ (V : Set (OrbitSurface Γ)) (a b : ℝ) (f : ℝ → OrbitSurface Γ) (K : ℝ≥0),
      IsOpen V ∧ q ∈ V ∧ LipschitzOnWith K f (Icc a b) ∧
      V ∩ {p : OrbitSurface Γ | u p = t} ⊆ f '' Icc a b := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  let F := realComplexLift Γ u
  have hDiff : ContDiffAt ℝ 1 F (z : ℂ) := (hHarmonic z hq).1.of_le (by norm_num)
  obtain ⟨W,a,b,f,K,hW,hMem,hLip,hArc⟩ := actual_plane_regular_level_local_arc F z t
    ((realComplexLift_projection Γ u z).trans hQt) hDiff (hReg z hq hQt)
  let V := OrbitSurface.projection Γ '' W
  have hV : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ hW
  have hPL : LipschitzOnWith K (OrbitSurface.projection Γ ∘ f) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact (OrbitSurface.dist_projection_le Γ _ _).trans (hLip.dist_le_mul x hx y hy)
  refine ⟨V,a,b,OrbitSurface.projection Γ ∘ f,K,hV,⟨z,hMem,rfl⟩,hPL,?_⟩
  rintro p ⟨⟨w,hw,rfl⟩,hwt⟩
  obtain ⟨s,hs,he⟩ := hArc ⟨hw,(realComplexLift_projection Γ u w).trans hwt⟩
  exact ⟨s,hs,congrArg (OrbitSurface.projection Γ) he⟩

/-- A finite cover by local Lipschitz arcs bounds the physical length of a compact set. -/
theorem hausdorff_one_finite_of_compact_arc_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : Set X) (hT : IsCompact T)
    (hArc : ∀ q : T, ∃ (V : Set X) (a b : ℝ) (f : ℝ → X) (K : ℝ≥0),
      IsOpen V ∧ q.val ∈ V ∧ LipschitzOnWith K f (Icc a b) ∧ T ∩ V ⊆ f '' Icc a b) :
    Measure.hausdorffMeasure 1 T < ⊤ := by
  let H := (Measure.hausdorffMeasure 1 : Measure X)
  choose V a b f K hOpen hMem hLip hCover using hArc
  have hFin (p : T) : H (T ∩ V p) < ⊤ := by
    have hL := (hLip p).hausdorffMeasure_image_le (d := 1) (by norm_num)
    rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc] at hL
    exact (measure_mono (hCover p)).trans_lt
      (hL.trans_lt (ENNReal.mul_lt_top (by simp) (by simp)))
  obtain ⟨S, hS⟩ := hT.elim_finite_subcover V hOpen
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hMem _⟩)
  have hU' : T ⊆ ⋃ i ∈ S, T ∩ V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨hi', hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi', hx, hi⟩⟩
  apply (measure_mono hU').trans_lt
  apply (measure_biUnion_finset_le S (fun i => T ∩ V i)).trans_lt
  exact ENNReal.sum_lt_top.mpr (fun i _ => hFin i)

/-- Every actual positive regular Green frontier has finite physical
one-dimensional Hausdorff measure, without using unit source. -/
theorem actual_green_regular_level_hausdorff_lt_top
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o})) (hBoundary : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (t : ℝ) (ht : 0 < t) (hReg : GreenRegularLevel Γ U o u t) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
      (frontier (positiveGreenSuperlevel U o u t)) < ⊤ := by
  let T := frontier (positiveGreenSuperlevel U o u t)
  have hEq : T = {q ∈ U \ {o} | u q = t} :=
    actual_green_regular_level_eq_frontier Γ U hU o ho u hCont hBoundary hPole t ht hReg
  have hK : IsCompact T := hCompact.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_mono fun _ hp => hp.1))
  apply hausdorff_one_finite_of_compact_arc_cover T hK
  intro q
  have hq : q.val ∈ {p ∈ U \ {o} | u p = t} := hEq ▸ q.property
  obtain ⟨V,a,b,f,K,hOpen,hMem,hLip,hCover⟩ :=
    actual_green_regular_level_local_arc Γ U o u hHarmonic t hReg q.val hq.1 hq.2
  exact ⟨V,a,b,f,K,hOpen,hMem,hLip,fun w hw => hCover
    ⟨hw.2, ((hEq ▸ hw.1) : w ∈ {p ∈ U \ {o} | u p = t}).2⟩⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
