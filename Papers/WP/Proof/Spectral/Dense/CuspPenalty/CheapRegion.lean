import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualComplementTopology

/-! The topological restrictions on a cheap penalized geodesic region.
These estimates use Gauss–Bonnet's area expression and the exact boundary
incidences of the given region. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry

open WP.External WP.Critical

universe u v w z

/-- The whole surface incurs its original cusp penalty. Its ratio is at
least β/(6π) in the range n ≥ g used in Appendix R. -/
theorem whole_surface_penalty_lower (g n : ℕ) (hng : g ≤ n)
    (hArea : 0 < 2 * (g : ℝ) - 2 + n) (β : ℝ) (hβ : 0 ≤ β) :
    β / (6 * Real.pi) ≤ β * (n : ℝ) / (2 * Real.pi * (2 * (g : ℝ) - 2 + n)) := by
  have hng' : (g : ℝ) ≤ n := by exact_mod_cast hng
  have hn : 2 * (g : ℝ) - 2 + n ≤ 3 * n := by linarith
  have hπ : 0 < 2 * Real.pi := by positivity
  apply (le_div_iff₀ (mul_pos hπ hArea)).2
  calc
    _ = β / 3 * (2 * (g : ℝ) - 2 + n) := by
      field_simp [Real.pi_ne_zero]; ring
    _ ≤ β / 3 * (3 * n) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- Arithmetic part of (R.3), with the original coefficient ϑu and
perimeter constant. The area (2π(d+a)) is positive even before the estimate
shows that the reduced complexity d is positive. -/
theorem cheap_reduced_complexity (d : ℤ) (a : ℕ) (ℓ β u : ℝ)
    (hArea : 0 < (d : ℝ) + a) (hℓ : 0 ≤ ℓ) (hu : 0 < u)
    (hβu : 4 * Real.pi * u ≤ β)
    (hCheap : ℓ + β * a ≤ u * (2 * Real.pi * ((d : ℝ) + a))) :
    1 ≤ d ∧ (a : ℝ) ≤ (2 * Real.pi * u / (β - 2 * Real.pi * u)) * d ∧
      ℓ ≤ 4 * Real.pi * u * d ∧
      2 * Real.pi * u / (β - 2 * Real.pi * u) ≤ 1 := by
  let p := 2 * Real.pi * u
  have hp : 0 < p := by dsimp [p]; positivity
  have hbp : 2 * p ≤ β := by dsimp [p]; linarith
  have hβp : 0 < β - p := by linarith
  have ha : (β - p) * (a : ℝ) ≤ p * d := by dsimp [p]; linarith
  have hdp : 0 < (d : ℝ) := by
    by_contra! hd
    have hnon : p * (d : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hd
    have hzero : (a : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right (ha.trans hnon) hβp
    linarith
  have hd : 1 ≤ d := by
    have hh : (0 : ℤ) < d := by exact_mod_cast hdp
    omega
  have hθ : p / (β - p) ≤ 1 := (div_le_iff₀ hβp).2 (by linarith)
  have haθ : (a : ℝ) ≤ p / (β - p) * d := by
    calc
      (a : ℝ) = (β - p) * (a : ℝ) / (β - p) := by field_simp
      _ ≤ p * (d : ℝ) / (β - p) := div_le_div_of_nonneg_right ha hβp.le
      _ = _ := by ring
  have had : (a : ℝ) ≤ d := haθ.trans (by simpa using mul_le_mul_of_nonneg_right hθ hdp.le)
  have hβ : 0 ≤ β := by linarith
  have ha₀ : 0 ≤ β * (a : ℝ) := mul_nonneg hβ (Nat.cast_nonneg a)
  have hlength : ℓ ≤ p * ((d : ℝ) + a) := by dsimp [p]; linarith
  refine ⟨hd,haθ,?_,hθ⟩
  calc
    ℓ ≤ p * ((d : ℝ) + a) := hlength
    _ ≤ p * ((d : ℝ) + d) := mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = _ := by dsimp [p]; ring

/-- (R.3) on the distinguished component of the original stable cut.
The degree of the distinguished component is its number of distinct
physical cut boundaries, one per actual edge. -/
theorem actual_cheap_region_topology {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b) = c)
    (ℓ β u : ℝ) (hℓ : 0 ≤ ℓ) (hu : 0 < u) (hβu : 4 * Real.pi * u ≤ β)
    (hCheap : ℓ + β * CutGraphData.cuspCount (T.cut o) c ≤
      u * (2 * Real.pi * ((reducedCutComplexity (T.cut o) c : ℝ) +
        CutGraphData.cuspCount (T.cut o) c))) :
    let d := reducedCutComplexity (T.cut o) c
    let θ := 2 * Real.pi * u / (β - 2 * Real.pi * u)
    1 ≤ d ∧ (CutGraphData.cuspCount (T.cut o) c : ℝ) ≤ θ * d ∧
      ℓ ≤ 4 * Real.pi * u * d ∧ θ ≤ 1 ∧
      ((T.cut o).genus c = 0 → 3 ≤ r) := by
  let D := T.cut o
  have hst := T.cut_stable o c
  change WP.Stable (D.genus c) (D.boundaryCount c) at hst
  rw [CutGraphData.boundaryCount_eq] at hst
  have hArea : 0 < (reducedCutComplexity D c : ℝ) + CutGraphData.cuspCount D c := by
    have h : (0 : ℤ) < reducedCutComplexity D c + CutGraphData.cuspCount D c := by
      unfold reducedCutComplexity WP.Stable at *
      omega
    exact_mod_cast h
  obtain ⟨hd,ha,hL,hθ⟩ :=
    cheap_reduced_complexity _ _ ℓ β u hArea hℓ hu hβu hCheap
  refine ⟨hd,ha,hL,hθ,?_⟩
  intro hg
  change D.genus c = 0 at hg
  rw [reducedCutComplexity, degree_of_one_incidence D c hc, hg] at hd
  omega

open Finset
open scoped BigOperators Classical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The four rows of (R.15) are exhaustive on the original cut when
there is a positive complement and at most two physical boundaries. -/
theorem actual_small_boundary_rows {g n r : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (hr : 1 ≤ r) (hr₂ : r ≤ 2)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b) = c)
    (hd : 1 ≤ reducedCutComplexity (T.cut o) c)
    (hnon : (positiveComplement (T.cut o) c).Nonempty) :
    let D := T.cut o
    let l := (planarOneBoundary D c).card
    let v := (planarTwoBoundaries D c).card
    let I := positiveComplement D c
    let p := ∑ j ∈ I, CutGraphData.degree D j
    1 ≤ D.genus c ∧ v = 0 ∧
      ((r = 1 ∧ l = 0 ∧ p = 1 ∧ I.card = 1) ∨
       (r = 2 ∧ l = 1 ∧ p = 1 ∧ I.card = 1) ∨
       (r = 2 ∧ l = 0 ∧ p = 2 ∧ I.card = 1) ∨
       (r = 2 ∧ l = 0 ∧ p = 2 ∧ I.card = 2)) := by
  dsimp only
  let D := T.cut o
  let I := positiveComplement D c
  let l := (planarOneBoundary D c).card
  let v := (planarTwoBoundaries D c).card
  let p := ∑ j ∈ I, CutGraphData.degree D j
  change 1 ≤ D.genus c ∧ v = 0 ∧
    ((r = 1 ∧ l = 0 ∧ p = 1 ∧ I.card = 1) ∨
     (r = 2 ∧ l = 1 ∧ p = 1 ∧ I.card = 1) ∨
     (r = 2 ∧ l = 0 ∧ p = 2 ∧ I.card = 1) ∨
     (r = 2 ∧ l = 0 ∧ p = 2 ∧ I.card = 2))
  have hE : r = l + 2 * v + p := (actual_complement_euler T o c hr hc).1
  have hP : I.card ≤ p := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using
      (sum_le_sum (s := I) (fun j _ => CutGraphData.degree_pos D hr (T.cut_connected o) j))
  have hI : 1 ≤ I.card := Finset.card_pos.mpr hnon
  change 1 ≤ reducedCutComplexity D c at hd
  rw [reducedCutComplexity, degree_of_one_incidence D c hc] at hd
  omega

/-- The exact genus and central complexity in the no-positive-complement
sector of (R.16), including genus contributed by planar two-boundary pieces. -/
theorem actual_no_positive_complement_topology {g n r : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (hr : 1 ≤ r)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b) = c)
    (hI : positiveComplement (T.cut o) c = ∅) :
    let D := T.cut o
    let l := (planarOneBoundary D c).card
    let v := (planarTwoBoundaries D c).card
    r = l + 2 * v ∧ g = D.genus c + v ∧
      reducedCutComplexity D c = 2 * (g : ℤ) - 2 + l := by
  obtain ⟨hEdges, hGenus, hComplex, _⟩ := actual_complement_euler T o c hr hc
  simp only [hI, sum_empty, add_zero, card_empty] at hEdges hGenus hComplex
  refine ⟨hEdges, ?_, ?_⟩
  · omega
  · omega

end WP.V5.DenseGeometry
