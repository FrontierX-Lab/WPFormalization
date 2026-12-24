import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalOneStep
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPreorderHeight

/-! Chernoff bounds for the literal ordinary ancestor addresses of the
original finite physical binary tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

/-- The weight of each actual physical ancestry path is dominated by the
weighted count at precisely its ordinary generation. -/
theorem actualOrdinaryPreorderPortPaths_prod_le_generation (t : OrdinaryExplorationTree)
    (f : ℕ → ℝ≥0∞) (p : List (List Bool)) (hp : p ∈ actualOrdinaryPreorderPortPaths t) :
    (p.map (fun a => f a.length)).prod ≤
      actualOrdinaryPhysicalGenerationWeight f p.length t.val.val := by
  induction p generalizing t with
  | nil => rfl
  | cons a p ih =>
    let r := ordinaryRootReadout t.val.val
    rw [actualOrdinaryPreorderPortPaths] at hp
    have hm := (List.mem_cons.mp hp).resolve_left (List.cons_ne_nil a p)
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    obtain ⟨q,hq,hEq⟩ := List.mem_map.mp hj
    cases hEq
    let hChild := ordinaryRootReadout_child_strict_and_size t j
    let child : OrdinaryExplorationTree := ⟨⟨r.2.2 j,hChild.1⟩,hChild.2.1⟩
    have hq' : p ∈ actualOrdinaryPreorderPortPaths child := hq
    change f (ordinaryRootBlackChildAddress r j).length * (p.map (fun a => f a.length)).prod ≤
      actualOrdinaryPhysicalGenerationWeight f (p.length + 1) t.val.val
    rw [actualOrdinaryPhysicalGenerationWeight]
    let w (k : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
      f (ordinaryRootBlackChildAddress r k).length *
        actualOrdinaryPhysicalGenerationWeight f p.length (r.2.2 k)
    change _ ≤ ∑ k, w k
    calc
      _ ≤ w j := mul_le_mul_of_nonneg_left (ih child hq') bot_le
      _ ≤ _ := Finset.single_le_sum (f := w) (fun _ _ => bot_le) (Finset.mem_univ j)

private theorem list_physical_address_exp_prod (p : List (List Bool)) (rate c : ℝ) :
    (p.map (fun a => ENNReal.ofReal (Real.exp (rate * ((a.length : ℝ) - c))))).prod =
      ENNReal.ofReal (Real.exp (rate * ((p.flatten.length : ℝ) - c * (p.length : ℝ)))) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons,List.prod_cons,ih,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,List.flatten_cons,List.length_append,List.length_cons,
      Nat.cast_add,Nat.cast_succ]
    congr 2
    ring

/-- A strict original tree has an actual depth-`h` ancestry path with the
specified signed physical displacement from `c` times ordinary depth. -/
def actualOrdinaryPhysicalPathTailSet (h : ℕ) (rate c a : ℝ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ p ∈ actualOrdinaryPreorderPortPaths u, p.length = h ∧
      a ≤ rate * ((p.flatten.length : ℝ) - c * (p.length : ℝ))}

/-- Exact finite Chernoff bound on either sign of the original physical
metric displacement, with the original marked black angular law on the RHS. -/
theorem actualOrdinaryPhysicalPathTailSet_measure_le (h : ℕ) (rate c a : ℝ) :
    criticalTreeMeasure (Real.pi / 2) (actualOrdinaryPhysicalPathTailSet h rate c a) ≤
      (∫⁻ d, ENNReal.ofReal (Real.exp (rate * ((actualBlackMutantPhysicalEdgeLength d : ℝ) - c)))
        ∂blackMutantRootMeasure)^h / ENNReal.ofReal (Real.exp a) := by
  let f (k : ℕ) := ENNReal.ofReal (Real.exp (rate * ((k : ℝ) - c)))
  let W := actualOrdinaryPhysicalGenerationWeight f h
  have hSet : actualOrdinaryPhysicalPathTailSet h rate c a ⊆
      {t | ENNReal.ofReal (Real.exp a) ≤ W t} := by
    rintro t ⟨u,rfl,p,hp,hh,ha⟩
    have hPath := actualOrdinaryPreorderPortPaths_prod_le_generation u f p hp
    have hProd : (p.map (fun b => f b.length)).prod =
        ENNReal.ofReal (Real.exp (rate * ((p.flatten.length : ℝ) - c * (p.length : ℝ)))) :=
      list_physical_address_exp_prod p rate c
    calc
      _ ≤ (p.map (fun b => f b.length)).prod := by
        rw [hProd]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ha)
      _ ≤ _ := by simpa only [hh] using hPath
  have hMarkov := meas_ge_le_lintegral_div
    (μ := criticalTreeMeasure (Real.pi / 2))
    (measurable_actualOrdinaryPhysicalGenerationWeight f h).aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).ne' (ENNReal.ofReal_ne_top (r := Real.exp a))
  rw [actualOrdinaryPhysicalGenerationWeight_eq_blackMutant] at hMarkov
  exact (measure_mono hSet).trans hMarkov

end WP.V5.Brownian.BC.OrdinaryOffspring
