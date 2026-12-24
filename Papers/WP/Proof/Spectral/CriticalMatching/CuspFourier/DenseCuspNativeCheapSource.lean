import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltySource
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyShape
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyLiftTransport
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CheapRegion

/-! A sublevel of the actual Appendix R penalty admits a genuinely cut
original source tuple of the correct topological sector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking WP.Critical
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {B : SourceBundle A hc} (W : ClassicalWPSource B) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ} (hs : Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "M" => A.model g n X
local notation "l" => chosenWPLift W g n hs X
local notation "Δ" => SL2Lift.group (sourceLift W g n hs X)
local instance nativeCheapSourceDiscrete : DiscreteTopology (l).group :=
  source_lift_discrete (M).surface l
local instance nativeCheapSourceFree : IsCancelSMul (l).group ℍ :=
  source_lift_free (M).surface l

/-- Formula (R.3) for any proper original geodesic subsurface below the
given penalty cutoff, with its actual marked topology and length. -/
theorem actual_native_penalty_region_cheap_shape
    (labels : Fin n ≃ ParabolicCuspClass (l).group)
    (R : NativePenaltyRegion Δ) (hR : 0 < R.rank)
    (β u : ℝ) (hu : 0 < u) (hβu : 4 * Real.pi * u ≤ β)
    (hRatio : R.ratio β ≤ u) :
    ∃ (r : ℕ) (_hr : 1 ≤ r) (_hRank : r ≤ 3 * g + n - 3) (L : ℝ)
      (σ : Window M r L) (o : T.Orbit g n r) (c : Fin (T.cut o).components),
      Nonempty ((descriptor M (hc g n X) l labels σ).Isomorphism (T.cut o)) ∧
      (∀ i, ∃! b : Fin 2, (T.cut o).edgeVertex (i,b) = c) ∧
      let d := reducedCutComplexity (T.cut o) c
      let θ := 2 * Real.pi * u / (β - 2 * Real.pi * u)
      1 ≤ d ∧ (CutGraphData.cuspCount (T.cut o) c : ℝ) ≤ θ * d ∧
      (∑ i, (M).curves.length (σ.val i)) ≤ 4 * Real.pi * u * d ∧ θ ≤ 1 ∧
      ((T.cut o).genus c = 0 → 3 ≤ r) := by
  classical
  obtain ⟨R', he, _, hR'⟩ := native_penalty_region_transport M (hc g n X)
    (sourceLift W g n hs X) l R
  have hr : 1 ≤ R'.rank := he.symm ▸ hR
  let L := ∑ i, Classes.length (l).group (R'.waist i)
  have hL (i : Fin R'.rank) : Classes.length (l).group (R'.waist i) ≤ L :=
    Finset.single_le_sum (fun j _ => (Classes.length_pos (l).group (R'.waist j)).le) (Finset.mem_univ i)
  obtain ⟨σ, c, _, hcSide, _, _, hEq⟩ := actual_native_penalty_region_shape M (hc g n X) l labels R' L β hL
  let D := descriptor M (hc g n X) l labels σ
  have hCatalogue : ∃! o : T.Orbit g n R'.rank, Nonempty (D.Isomorphism (T.cut o)) :=
    exists_unique_catalogue A T hc X labels σ
  obtain ⟨o, ⟨I⟩, _⟩ := hCatalogue
  let E := T.cut o
  let v := I.vertexEquiv c
  have hSide (i : Fin R'.rank) : ∃! b : Fin 2, E.edgeVertex (i,b) = v := by
    obtain ⟨b, hb, hUniq⟩ := hcSide i
    cases ht : I.flip i
    · refine ⟨b, ?_, fun b' hb' => hUniq b' (I.vertexEquiv.injective ?_)⟩
      · have h := I.edge_eq i b
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        exact h.symm.trans (congrArg I.vertexEquiv (show D.edgeVertex (i,b) = c from hb))
      · rw [I.edge_eq, ht]
        exact hb'
    · refine ⟨b.rev, ?_, fun b' hb' => ?_⟩
      · have h := I.edge_eq i b
        rw [ht, ite_eq_left rfl, hb] at h
        exact h.symm
      · have h := I.edge_eq i b'.rev
        rw [ht, ite_eq_left rfl, Fin.rev_rev] at h
        have hh : b'.rev = b := hUniq b'.rev (I.vertexEquiv.injective (h.trans hb'))
        simpa only [Fin.rev_rev] using congrArg Fin.rev hh
  have hCusp : CutGraphData.cuspCount D c = CutGraphData.cuspCount E v := by
    apply Fintype.card_congr ((Equiv.refl (Fin n)).subtypeEquiv ?_)
    intro j
    change D.cuspVertex j = c ↔ E.cuspVertex j = v
    rw [← I.cusp_eq]
    exact I.vertexEquiv.injective.eq_iff.symm
  have hEq' : R'.ratio β = ((∑ i, (M).curves.length (σ.val i)) + β * CutGraphData.cuspCount E v) /
      (2 * Real.pi * (2 * (E.genus v : ℝ) + (E.boundaryCount v : ℝ) - 2)) := by
    rw [hEq]
    change ((∑ i, (M).curves.length (σ.val i)) + β * CutGraphData.cuspCount D c) / _ = _
    rw [hCusp, I.genus_eq, I.boundaryCount_eq]
  have hAreaPos : 0 < 2 * Real.pi * (2 * (E.genus v : ℝ) + (E.boundaryCount v : ℝ) - 2) := by
    have h : (2 : ℝ) < 2 * (E.genus v : ℝ) + (E.boundaryCount v : ℝ) := by exact_mod_cast T.cut_stable o v
    exact mul_pos (by positivity) (by linarith)
  have hRu : R'.ratio β ≤ u := (hR' β).trans_le hRatio
  rw [hEq'] at hRu
  have hCheap := (div_le_iff₀ hAreaPos).mp hRu
  have hAreaEq : 2 * Real.pi * (2 * (E.genus v : ℝ) + (E.boundaryCount v : ℝ) - 2) =
      2 * Real.pi * ((reducedCutComplexity E v : ℝ) + CutGraphData.cuspCount E v) := by
    rw [CutGraphData.boundaryCount_eq, reducedCutComplexity]
    push_cast
    ring
  rw [hAreaEq] at hCheap
  have hℓ : 0 ≤ ∑ i, (M).curves.length (σ.val i) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← primitiveEquiv_length (M).surface (hc g n X) (M).curves l]
    exact (Classes.length_pos _ _).le
  exact ⟨R'.rank, hr, E.edges_le (T.cut_stable o) (T.cut_euler o), L, σ, o, v, ⟨I⟩, hSide,
    actual_cheap_region_topology T o v hSide _ β u hℓ hu hβu hCheap⟩

/-- A strict margin avoids choosing a minimizer of the original infimum.
The whole-surface term is excluded by its exact original cusp count. Every
remaining witness uses a true marked shape and satisfies the R.3 bounds. -/
theorem source_native_geodesic_penalty_sublevel_shape
    (labels : Fin n ≃ ParabolicCuspClass (l).group) (hng : g ≤ n)
    (β u : ℝ) (hu : 0 < u) (hβu : 12 * Real.pi * u ≤ β)
    (hSmall : nativeGeodesicPenaltyInfimum Δ β ≤ u) :
    ∃ (r : ℕ) (_hr : 1 ≤ r) (_hRank : r ≤ 3 * g + n - 3) (L : ℝ)
      (σ : Window M r L) (o : T.Orbit g n r) (c : Fin (T.cut o).components),
      Nonempty ((descriptor M (hc g n X) l labels σ).Isomorphism (T.cut o)) ∧
      (∀ i, ∃! b : Fin 2, (T.cut o).edgeVertex (i,b) = c) ∧
      let d := reducedCutComplexity (T.cut o) c
      let θ := 2 * Real.pi * (2*u) / (β - 2 * Real.pi * (2*u))
      1 ≤ d ∧ (CutGraphData.cuspCount (T.cut o) c : ℝ) ≤ θ * d ∧
      (∑ i, (M).curves.length (σ.val i)) ≤ 4 * Real.pi * (2*u) * d ∧ θ ≤ 1 ∧
      ((T.cut o).genus c = 0 → 3 ≤ r) := by
  classical
  let whole := β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal
  let ratios := {whole} ∪ range (fun R : NativePenaltyRegion Δ => R.ratio β)
  have hFin : ratios.Nonempty := ⟨whole, Or.inl rfl⟩
  have hLt : sInf ratios < 2*u := hSmall.trans_lt (by linarith)
  have hβnon : 0 ≤ β := (by positivity : 0 ≤ 12 * Real.pi * u).trans hβu
  have hWhole : 2*u ≤ whole := by
    have hStable : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
    change _ ≤ β * (Nat.card (ParabolicCuspClass Δ) : ℝ) / (OrbitSurface.area Δ univ).toReal
    rw [source_native_whole_penalty_eq W hs X β]
    apply (show 2*u ≤ β / (6 * Real.pi) from
      (le_div_iff₀ (by positivity : 0 < 6 * Real.pi)).mpr (by nlinarith only [hβu])).trans
    exact whole_surface_penalty_lower g n hng (by linarith) β hβnon
  obtain ⟨p, hp, hpLt⟩ := exists_lt_of_csInf_lt hFin hLt
  have hChoose : ∃ R : NativePenaltyRegion Δ, 0 < R.rank ∧ R.ratio β < 2*u := by
    rcases hp with (hh | ⟨R, rfl⟩)
    · change p = whole at hh
      rw [hh] at hpLt
      exact (not_lt_of_ge hWhole hpLt).elim
    · by_cases hz : R.rank = 0
      · have hh := native_penalty_region_ratio_of_rank_zero Δ R hz β
        change R.ratio β = whole at hh
        change R.ratio β < 2 * u at hpLt
        rw [hh] at hpLt
        exact (not_lt_of_ge hWhole hpLt).elim
      · exact ⟨R, Nat.pos_of_ne_zero hz, hpLt⟩
  obtain ⟨R, hR, hRatio⟩ := hChoose
  have h8 : 4 * Real.pi * (2*u) ≤ β := by
    nlinarith only [hβu, mul_nonneg Real.pi_pos.le hu.le]
  exact actual_native_penalty_region_cheap_shape A hc W T hs X labels R hR β (2*u)
    (by positivity) h8 hRatio.le

end WP.V5.Stage1.DenseCuspZero
