import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedRedAngularWindow

/-! Physical angular mass in a time interval of the same original
normalized full-area sample used in Y.13. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators unitInterval

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

/-- Disjoint clipped physical red arcs in a fixed contour interval give
an explicit lower bound for its original full-area time probability. -/
theorem actual_fullAreaContourTimeKernel_angular_window_lower
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (abscissa : StrictFiniteTree 0 → I → ℝ) (hA : ∀ v, StrictMono (abscissa v))
    (hMeas : ∀ u, Measurable (fun v => abscissa v u)) (s u : I)
    {m : ℕ} (c R a b : Fin m → ℝ) (hR : ∀ i, 0 < R i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ Real.pi)
    (hInto : ∀ i, redArcAbscissas (c i) (R i) (a i) (b i) ⊆
      Ico (0:ℝ) 1 ∩ Icc (abscissa t s) (abscissa t u))
    (hDis : Pairwise fun i j => Disjoint (redArcAbscissas (c i) (R i) (a i) (b i))
      (redArcAbscissas (c j) (R j) (a j) (b j))) :
    let G := (F.realize t).cusps.lift.group
    let P := finiteOriginUnitFrame t (F.realize t)
    (∀ i, EqOn (originRedHeight G P) (redArcBottom (c i) (R i))
       (redArcAbscissas (c i) (R i) (a i) (b i))) →
    let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (abscissa p.1)
      (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
    (∑ i, (b i-a i)) / (2*Real.pi*(t.val.1.numLeaves:ℝ)) ≤
      (fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F)
        time t).real (Icc s u) := by
  intro G P hArc time
  let Λ := finiteCofiniteGroup F t
  let W := ⋃ i, redArcAbscissas (c i) (R i) (a i) (b i)
  let U := {z : ℍ | P⁻¹ • finiteOriginLift F (t,z) ∈ developedAbove (originRedHeight G P) W 0}
  let μ := fullAreaUpstairsKernel Λ
  have hW : MeasurableSet W := MeasurableSet.iUnion (fun i => measurableSet_Ioo)
  have hWithin : W ⊆ Ico (0:ℝ) 1 := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hInto i hi).1
  have hTime : Measurable time := measurable_finiteOriginContourTime F abscissa
    (fun t => (hA t).monotone) hMeas
  have hSub : U ⊆ (fun z : ℍ => time (t,z)) ⁻¹' Icc s u := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    have hx := (hInto i hi).2
    change developedContourTime (abscissa t) ((P⁻¹) • finiteOriginLift F (t,z)).re ∈ Icc s u
    exact ⟨le_sSup hx.1,sSup_le (fun _ hy => (hA t).le_iff_le.mp (hy.trans hx.2))⟩
  have hJoin : developedAbove (originRedHeight G P) W 0 =
      ⋃ i, developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) 0 := by
    ext z
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [hArc i hi] at hy
      exact mem_iUnion.mpr ⟨i,hi,hy⟩
    · intro hz
      obtain ⟨i,hi,hy⟩ := mem_iUnion.mp hz
      rw [←hArc i hi] at hy
      exact ⟨mem_iUnion.mpr ⟨i,hi⟩,hy⟩
  have hMass : area Λ.val univ = ENNReal.ofReal (2*Real.pi*(t.val.1.numLeaves:ℝ)) := by
    exact (F.realize t).geometry.area_mass.trans (finite_realization_area t.val (F.realize t))
  have hProb : μ U = (area Λ.val univ)⁻¹ * ∑ i, ENNReal.ofReal (b i-a i) := by
    rw [show μ U = (area Λ.val univ)⁻¹ * volume (developedAbove (originRedHeight G P) W 0) from
      finiteOrigin_actual_fullArea_developed_window_probability F t W hW hWithin 0 le_rfl,
      hJoin, volume_developed_redArc_windows c R a b 0 hR ha hab hb hDis]
    simp
  have h0 : 0 ≤ ∑ i, (b i-a i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hab i))
  have harea : 0 < 2*Real.pi*(t.val.1.numLeaves:ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr t.val.1.numLeaves_pos)
  have hReal : (μ U).toReal = (∑ i, (b i-a i)) / (2*Real.pi*(t.val.1.numLeaves:ℝ)) := by
    rw [hProb,hMass, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i)),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal harea.le, ENNReal.toReal_ofReal h0,
      div_eq_mul_inv,mul_comm]
  change (∑ i, (b i-a i)) / (2*Real.pi*(t.val.1.numLeaves:ℝ)) ≤
    (fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F) time t
      (Icc s u)).toReal
  have hSlice : Measurable (fun z : ℍ => time (t,z)) := hTime.comp measurable_prodMk_left
  rw [← hReal, fullAreaContourTimeKernel_apply _ _ _ hTime,Measure.map_apply hSlice measurableSet_Icc]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hSub)

/-- The original time probability of a clipped window is at least its
clock length up to the complete-vertex count deficit and one endpoint.
The angles are the actual circular strip coordinates used by area. -/
theorem actual_fullAreaContourTimeKernel_of_counted_angular_window
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (abscissa : StrictFiniteTree 0 → I → ℝ) (hA : ∀ v, StrictMono (abscissa v))
    (hMeas : ∀ u, Measurable (fun v => abscissa v u)) (s u : I)
    {k : ℕ} (c R a b : Fin (k+1) → ℝ) (hR : ∀ i, 0 < R i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ Real.pi)
    (hInto : ∀ i, redArcAbscissas (c i) (R i) (a i) (b i) ⊆
      Ico (0:ℝ) 1 ∩ Icc (abscissa t s) (abscissa t u))
    (hDis : Pairwise fun i j => Disjoint (redArcAbscissas (c i) (R i) (a i) (b i))
      (redArcAbscissas (c j) (R j) (a j) (b j)))
    (vertex : Fin k → Vertex (.inl t.val)) (complete : Finset (Vertex (.inl t.val)))
    (hComplete : complete ⊆ Finset.univ.image vertex)
    (hWeight : ∀ j : Fin k, 0 ≤ b j.succ-a j.castSucc)
    (hFull : ∀ v ∈ complete,
      Real.pi ≤ ∑ j ∈ Finset.univ.filter (fun j => vertex j = v), (b j.succ-a j.castSucc))
    (err : ℝ) (hCount : 2*(t.val.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤ (complete.card:ℝ)+err) :
    let G := (F.realize t).cusps.lift.group
    let P := finiteOriginUnitFrame t (F.realize t)
    (∀ i, EqOn (originRedHeight G P) (redArcBottom (c i) (R i))
       (redArcAbscissas (c i) (R i) (a i) (b i))) →
    let time (p : StrictFiniteTree 0 × ℍ) := developedContourTime (abscissa p.1)
      (((finiteOriginUnitFrame p.1 (F.realize p.1))⁻¹) • finiteOriginLift F p).re
    (u:ℝ)-(s:ℝ) - (1+err)/(2*(t.val.1.numLeaves:ℝ)) ≤
      (fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F)
        time t).real (Icc s u) := by
  intro G P hArc time
  let left (j : Fin (k+1)) := Real.pi/2-b j
  let right (j : Fin (k+1)) := Real.pi/2-a j
  have hLeft : left 0 ∈ Icc (-Real.pi/2) (Real.pi/2) :=
    ⟨by dsimp only [left]; linarith only [hb 0], sub_le_self _ ((ha 0).trans (hab 0))⟩
  have hRight : right (Fin.last k) ∈ Icc (-Real.pi/2) (Real.pi/2) :=
    ⟨by dsimp only [right]; linarith only [(hab (Fin.last k)).trans (hb (Fin.last k))],
      sub_le_self _ (ha (Fin.last k))⟩
  have hAngle (j : Fin (k+1)) : right j-left j = b j-a j := by dsimp [left,right]; ring
  have hSplice (j : Fin k) : right j.castSucc-left j.succ = b j.succ-a j.castSucc := by
    dsimp [left,right]
    ring
  have hLower := contour_red_window_area_clock_lower t.val.1.numLeaves k t.val.1.numLeaves_pos
    left right hLeft hRight vertex complete hComplete
    (fun j => (hSplice j).symm ▸ hWeight j)
    (fun v hv => by simpa only [hSplice] using hFull v hv) ((u:ℝ)-(s:ℝ)) err hCount
  simp only [hAngle] at hLower
  exact hLower.trans (actual_fullAreaContourTimeKernel_angular_window_lower F t abscissa hA hMeas s u
    c R a b hR ha hab hb hInto hDis hArc)

end WP.V5.Brownian.BC
