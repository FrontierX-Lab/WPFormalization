import Papers.WP.Proof.Critical.CutGraphData
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.CutIntegral

/-! The complementary branches of the same physical cut in Appendix R.
The distinguished component stays marked, and parallel cut edges retain
both of their incidences. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry

open WP.External WP.Critical Finset MeasureTheory
open scoped BigOperators ENNReal Classical

universe u v w z

variable {n r : ℕ} (D : MulticurveCutData n r)

local notation "deg" => CutGraphData.degree
local notation "cusps" => CutGraphData.cuspCount

/-- The reduced Euler complexity omits the original cusps. It is signed
because a genus-zero component with one boundary has complexity −1. -/
def reducedCutComplexity (c : Fin D.components) : ℤ :=
  2 * (D.genus c : ℤ) - 2 + deg D c

/-- The actual cut vertices other than the distinguished component. -/
def complementaryVertices (c : Fin D.components) : Finset (Fin D.components) :=
  univ.erase c

def planarOneBoundary (c : Fin D.components) : Finset (Fin D.components) :=
  (complementaryVertices D c).filter fun j => D.genus j = 0 ∧ deg D j = 1

def planarTwoBoundaries (c : Fin D.components) : Finset (Fin D.components) :=
  (complementaryVertices D c).filter fun j => D.genus j = 0 ∧ deg D j = 2

/-- All remaining actual complement components. Connectedness of the
original cut implies these have positive reduced Euler complexity. -/
def positiveComplement (c : Fin D.components) : Finset (Fin D.components) :=
  (complementaryVertices D c \ planarOneBoundary D c) \ planarTwoBoundaries D c

theorem degree_of_one_incidence (c : Fin D.components)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, D.edgeVertex (e, b) = c) :
    deg D c = r := by
  let f : {e : Fin r × Fin 2 // D.edgeVertex e = c} → Fin r := fun e => e.val.1
  have hi : Function.Injective f := by
    rintro ⟨⟨e, b⟩, hb⟩ ⟨⟨e', b'⟩, hb'⟩ he
    change e = e' at he
    subst e'
    obtain ⟨j, _, hj⟩ := hc e
    exact Subtype.ext (Prod.ext rfl ((hj b hb).trans (hj b' hb').symm))
  have hs : Function.Surjective f := by
    intro e
    obtain ⟨b, hb, _⟩ := hc e
    exact ⟨⟨(e,b),hb⟩,rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (Fintype.card_fin r)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The three exact equations of (R.4) on the actual stable cut orbit.
The root is the marked embedded side with exactly one end of each physical
boundary edge. Each planar exceptional piece has the stated cusp count. -/
theorem actual_complement_euler {g : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (hr : 1 ≤ r)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b) = c) :
    let D := T.cut o
    let l := (planarOneBoundary D c).card
    let v := (planarTwoBoundaries D c).card
    let I := positiveComplement D c
    let p := ∑ j ∈ I, deg D j
    let d := reducedCutComplexity D c
    let Δ := ∑ j ∈ I, reducedCutComplexity D j
    r = l + 2 * v + p ∧
      g + (l + v + I.card) = D.genus c + (∑ j ∈ I, D.genus j) + r ∧
      Δ = 2 * (g : ℤ) - 2 - d + l ∧
      Δ = 2 * (g : ℤ) - 2 * (D.genus c : ℤ) - 2 * (v : ℤ) - p ∧
      (∀ j ∈ I, 1 ≤ reducedCutComplexity D j) ∧
      (∀ j ∈ planarOneBoundary D c, 2 ≤ cusps D j) ∧
      (∀ j ∈ planarTwoBoundaries D c, 1 ≤ cusps D j) := by
  dsimp only
  let D := T.cut o
  let U := complementaryVertices D c
  let L := planarOneBoundary D c
  let V := planarTwoBoundaries D c
  let I := positiveComplement D c
  have hL : L ⊆ U := filter_subset _ _
  have hV : V ⊆ U \ L := by
    intro j hj
    obtain ⟨hjU, hjg, hjd⟩ := mem_filter.mp hj
    refine mem_sdiff.mpr ⟨hjU, ?_⟩
    intro h
    have he := (mem_filter.mp h).2.2
    omega
  have hI : I = (U \ L) \ V := rfl
  have hsplit (f : Fin D.components → ℕ) :
      (∑ j ∈ I, f j) + (∑ j ∈ V, f j) + (∑ j ∈ L, f j) = ∑ j ∈ U, f j := by
    rw [hI, sum_sdiff hV, sum_sdiff hL]
  have hsize : I.card + V.card + L.card = U.card := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] using hsplit (fun _ => (1 : ℕ))
  have hU : U.card + 1 = D.components := by
    dsimp only [U, complementaryVertices]
    simpa only [card_univ, Fintype.card_fin] using
      card_erase_add_one (s := (univ : Finset (Fin D.components))) (mem_univ c)
  have hroot := degree_of_one_incidence D c hc
  have hdegree : (∑ j ∈ U, deg D j) + deg D c = 2 * r := by
    dsimp only [U, complementaryVertices]
    rw [sum_erase_add _ _ (mem_univ c), CutGraphData.sum_degree]
  have hdegL : (∑ j ∈ L, deg D j) = L.card := by
    rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2.2)]
    simp
  have hdegV : (∑ j ∈ V, deg D j) = 2 * V.card := by
    rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2.2)]
    simp [mul_comm]
  have hdeg := hsplit (deg D)
  rw [hdegL,hdegV] at hdeg
  have hrEq : r = L.card + 2 * V.card + ∑ j ∈ I, deg D j := by omega
  have hgL : (∑ j ∈ L, D.genus j) = 0 :=
    sum_eq_zero fun j hj => (mem_filter.mp hj).2.1
  have hgV : (∑ j ∈ V, D.genus j) = 0 :=
    sum_eq_zero fun j hj => (mem_filter.mp hj).2.1
  have hg := hsplit D.genus
  rw [hgL,hgV,add_zero,add_zero] at hg
  have hgenus : (∑ j ∈ U, D.genus j) + D.genus c + r + 1 = g + D.components := by
    dsimp only [U, complementaryVertices]
    rw [sum_erase_add _ _ (mem_univ c)]
    exact T.cut_euler o
  have hgEq : g + (L.card + V.card + I.card) = D.genus c + (∑ j ∈ I, D.genus j) + r := by
    omega
  have hDs : (∑ j ∈ I, reducedCutComplexity D j) =
      2 * ((∑ j ∈ I, D.genus j : ℕ) : ℤ) - 2 * (I.card : ℤ) +
        ((∑ j ∈ I, deg D j : ℕ) : ℤ) := by
    simp only [reducedCutComplexity, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_sum, mul_comm]
  have hrZ : (r : ℤ) = (L.card : ℤ) + 2 * (V.card : ℤ) +
      ((∑ j ∈ I, deg D j : ℕ) : ℤ) := by exact_mod_cast hrEq
  have hgZ : (g : ℤ) + ((L.card : ℤ) + V.card + I.card) =
      (D.genus c : ℤ) + ((∑ j ∈ I, D.genus j : ℕ) : ℤ) + r := by exact_mod_cast hgEq
  have hrootZ : (deg D c : ℤ) = r := by exact_mod_cast hroot
  refine ⟨hrEq, hgEq, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ j ∈ I, reducedCutComplexity D j) = 2 * (g : ℤ) - 2 -
      reducedCutComplexity D c + L.card
    rw [hDs, reducedCutComplexity, hrootZ]
    omega
  · change (∑ j ∈ I, reducedCutComplexity D j) = 2 * (g : ℤ) -
      2 * (D.genus c : ℤ) - 2 * (V.card : ℤ) - ((∑ j ∈ I, deg D j : ℕ) : ℤ)
    rw [hDs]
    omega
  · intro j hj
    have hd := CutGraphData.degree_pos D hr (T.cut_connected o) j
    have hjV := (mem_sdiff.mp hj).2
    have hjL := (mem_sdiff.mp (mem_sdiff.mp hj).1).2
    have hjU := (mem_sdiff.mp (mem_sdiff.mp hj).1).1
    have h₁ : ¬ (D.genus j = 0 ∧ deg D j = 1) := fun h => hjL (mem_filter.mpr ⟨hjU,h⟩)
    have h₂ : ¬ (D.genus j = 0 ∧ deg D j = 2) := fun h => hjV (mem_filter.mpr ⟨hjU,h⟩)
    change (1 : ℤ) ≤ 2 * (D.genus j : ℤ) - 2 + deg D j
    omega
  · intro j hj
    have ⟨_, hjg, hjd⟩ := mem_filter.mp hj
    have hst := T.cut_stable o j
    rw [CutGraphData.boundaryCount_eq, hjg,hjd] at hst
    unfold WP.Stable at hst
    omega
  · intro j hj
    have ⟨_, hjg, hjd⟩ := mem_filter.mp hj
    have hst := T.cut_stable o j
    rw [CutGraphData.boundaryCount_eq, hjg,hjd] at hst
    unfold WP.Stable at hst
    omega

/-- For a genuine cut orbit the whole length/twist integral in (R.7) is
bounded by its geometric zero-boundary product times the stated factor.
The cutoff is the total perimeter (4πud). -/
theorem actual_cusp_penalty_length {g : ℕ} (o : T.Orbit g n r)
    (hr : 1 ≤ r) (d : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    let D := T.cut o
    let B := 4 * Real.pi * u * (d : ℝ)
    (∫⁻ x : Fin r → ℝ in {x | ∀ e, 0 ≤ x e},
      WP.V5.CompetingCuts.sumLengthTest r B x * ENNReal.ofReal (D.volumeProduct G x) *
        ∏ e, ENNReal.ofReal (x e)) ≤
      ENNReal.ofReal (WP.V5.CompetingCuts.cutCuspVolume P D *
        Real.exp B * B ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
  exact WP.V5.CompetingCuts.actual_cut_simplex_integral_upper G (T.cut o)
    (T.cut_stable o) (CutGraphData.boundaryCount_pos _ hr (T.cut_connected o)) hr _ (by positivity)

end WP.V5.DenseGeometry
