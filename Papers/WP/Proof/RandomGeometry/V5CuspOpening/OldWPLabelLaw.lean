import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.FreeIff
import Papers.WP.Proof.RandomGeometry.PantsWindowIntegrability

/-! An independent uniformly sampled cusp label of the old WP surface
stays independent and uniform in its own finite tree chart. The physical
realization retains the fixed origin label and the distinguished leaf. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u v w
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource

private theorem labelMap_left_inverse (N : ℕ) (p : Equiv.Perm (Fin N)) :
    Function.LeftInverse (labelMap N p.symm) (labelMap N p) := by
  intro j
  by_cases hz : j.val = 0
  · have hj : j = 0 := Fin.ext hz
    subst j
    simp [labelMap]
  by_cases ho : j.val = N+1
  · let origin : Fin (N+2) := ⟨N+1,Nat.lt_succ_self (N+1)⟩
    have hj : j = origin := Fin.ext ho
    subst j
    simp [labelMap,origin]
  let i : Fin N := ⟨j.val-1,by omega⟩
  have hp := (p i).isLt
  have hq : (p i).val+1 < N+2 := by omega
  let k : Fin (N+2) := ⟨(p i).val+1,hq⟩
  have hForward : labelMap N p j = k := by
    simp only [labelMap,dite_eq_right hz,dite_eq_right ho]
    rfl
  rw [hForward]
  have hk₀ : k.val ≠ 0 := by dsimp [k]; omega
  have hk₁ : k.val ≠ N+1 := by dsimp [k]; omega
  have hi : (⟨k.val-1,by dsimp [k]; omega⟩ : Fin N) = p i := by
    apply Fin.ext
    change ((p i).val+1)-1 = _
    omega
  apply Fin.ext
  simp only [labelMap,dite_eq_right hk₀,dite_eq_right hk₁]
  change (p.symm (⟨k.val-1, _⟩ : Fin N)).val+1 = j.val
  rw [hi,p.symm_apply_apply]
  change (j.val-1)+1 = j.val
  omega

theorem labelMap_bijective (N : ℕ) (p : Equiv.Perm (Fin N)) :
    Function.Bijective (labelMap N p) :=
  ⟨(labelMap_left_inverse N p).injective,
    (labelMap_left_inverse N p.symm).surjective⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
  {F : ClassicalFiniteGeometrySource}

/-- Sample a physical cusp uniformly on the same old WP surface, then
read its label in the actual code. Its joint law is the old code law
times uniform counting, with all (N+2) cusps represented once. -/
theorem old_wp_uniform_cusp_in_tree_joint_law (D : ClassicalFiniteWPDictionary B N hs W F) :
    let μ := wpProbability G 0 (N+2)
    let ν := ((N+2 : ℕ) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin (N+2)))
    (μ.prod ν).map (fun p => (D.encode p.1,labelMap N (D.encode p.1).2 p.2)) =
      (μ.map D.encode).prod ν := by
  let μ := wpProbability G 0 (N+2)
  let ν := ((N+2 : ℕ) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin (N+2)))
  let f : G.Moduli 0 (N+2) (fun _ => 0) × Fin (N+2) →
      (FiniteTree × Equiv.Perm (Fin N)) × Fin (N+2) :=
    fun p => (D.encode p.1,labelMap N (D.encode p.1).2 p.2)
  let _ : IsFiniteMeasure μ := WP.RandomGeometry.wpProbability_isFinite G 0 (N+2)
  let _ : IsFiniteMeasure ν := ⟨by
    rw [show ν univ = ((N+2 : ℕ) : ℝ≥0∞)⁻¹ *
        (Measure.count : Measure (Fin (N+2))) univ from rfl]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) (measure_lt_top _ _)⟩
  have hMap : Measurable f :=
    (D.measurable_encode.comp measurable_fst).prodMk
      ((measurable_of_countable fun p : Equiv.Perm (Fin N) × Fin (N+2) =>
        labelMap N p.1 p.2).comp
        ((measurable_snd.comp (D.measurable_encode.comp measurable_fst)).prodMk measurable_snd))
  change Measure.map f (μ.prod ν) = (μ.map D.encode).prod ν
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.map_apply hMap (hS.prod hT),Measure.prod_apply (hMap (hS.prod hT)),
    Measure.prod_prod,Measure.map_apply D.measurable_encode hS,
    mul_comm,←setLIntegral_const,←lintegral_indicator (D.measurable_encode hS)]
  apply lintegral_congr
  intro X
  by_cases hX : D.encode X ∈ S
  · rw [indicator_of_mem (show X ∈ D.encode ⁻¹' S from hX)]
    have hEq : Prod.mk X ⁻¹' (f ⁻¹' (S ×ˢ T)) = labelMap N (D.encode X).2 ⁻¹' T := by
      ext j
      simp [f,hX]
    rw [hEq]
    change ((N+2 : ℕ) : ℝ≥0∞)⁻¹ * Measure.count (labelMap N (D.encode X).2 ⁻¹' T) =
      ((N+2 : ℕ) : ℝ≥0∞)⁻¹ * Measure.count T
    rw [Measure.count_apply ((measurable_of_countable _ : Measurable (labelMap N (D.encode X).2)) hT),
      Measure.count_apply hT,Set.encard_preimage_of_bijective (labelMap_bijective N (D.encode X).2)]
  · rw [indicator_of_notMem (show X ∉ D.encode ⁻¹' S from hX)]
    have hEq : Prod.mk X ⁻¹' (f ⁻¹' (S ×ˢ T)) = ∅ := by
      ext j
      simp [f,hX]
    simp only [hEq,measure_empty]

open WP.V5.Brownian.BC.CyclicReroot

private theorem successor_opening_cell_map (s : Shape) :
    (cellMeasure 0 s).map (successorCoordinates s) = cellMeasure 0 (successorShape s) := by
  let e := successorCoordinates s
  let S := {x : Coordinates s | Common.StrictAdmissible 0 s x}
  let T := {x : Coordinates (successorShape s) |
    Common.StrictAdmissible 0 (successorShape s) x}
  have hEq : S = e ⁻¹' T := Set.ext fun x => (successorCoordinates_free_iff s x).symm
  rw [Common.Followup.cellMeasure_eq_strict,Common.Followup.cellMeasure_eq_strict]
  change ((angleVolume s).restrict S).map e = (angleVolume (successorShape s)).restrict T
  have hMap : (angleVolume s).map e = angleVolume (successorShape s) :=
    (successorCoordinates_measurePreserving s).map_eq
  rw [hEq,←e.restrict_map,hMap]

theorem measurable_successor_opening_tree : Measurable successorFiniteTree := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  exact (WP.V5.BC.measurable_sigma_inclusion (successorShape s)).comp
    (successorCoordinates s).measurable

private theorem successor_finite_cell_sum_map (N : ℕ) :
    (finiteCellSum N).map successorFiniteTree = finiteCellSum N := by
  let μ (s : Shape) : Measure FiniteTree :=
    if s.numLeaves = N then (cellMeasure 0 s).map (Sigma.mk s) else 0
  change (Measure.sum μ).map successorFiniteTree = Measure.sum μ
  rw [Measure.map_sum measurable_successor_opening_tree.aemeasurable]
  calc
    Measure.sum (fun s => (μ s).map successorFiniteTree) =
        Measure.sum (fun s => μ (successorShapeEquiv s)) := by
      congr 1
      funext s
      change (if s.numLeaves = N then (cellMeasure 0 s).map (Sigma.mk s) else 0).map successorFiniteTree =
        if (successorShape s).numLeaves = N then
          (cellMeasure 0 (successorShape s)).map (Sigma.mk (successorShape s)) else 0
      rw [successor_numLeaves]
      split_ifs
      · rw [Measure.map_map measurable_successor_opening_tree (WP.V5.BC.measurable_sigma_inclusion s)]
        change (cellMeasure 0 s).map (Sigma.mk (successorShape s) ∘ successorCoordinates s) = _
        rw [←Measure.map_map (WP.V5.BC.measurable_sigma_inclusion (successorShape s))
          (successorCoordinates s).measurable,successor_opening_cell_map]
      · exact Measure.map_zero _
    _ = _ := Measure.sum_comp_equiv successorShapeEquiv μ

/-- The exact finite tree law on the original old WP sample is invariant
under advancing to the next non-origin cusp in the cyclic leaf order.
The shape and both free angle coordinates at each vertex are transported
by the verified tree recursor. -/
theorem old_wp_tree_next_cusp_law (D : ClassicalFiniteWPDictionary B N hs W F) (k : ℕ) :
    (wpProbability G 0 (N+2)).map (fun X => successorFiniteTree^[k] (D.encode X).1) =
      fixedSizeTreeMeasure 0 N := by
  have hInvariant : MeasurePreserving successorFiniteTree (fixedSizeTreeMeasure 0 N)
      (fixedSizeTreeMeasure 0 N) := by
    refine ⟨measurable_successor_opening_tree,?_⟩
    change ((treeCoefficient N 0)⁻¹ • finiteCellSum N).map successorFiniteTree =
      (treeCoefficient N 0)⁻¹ • finiteCellSum N
    rw [Measure.map_smul _ measurable_successor_opening_tree.aemeasurable,
      successor_finite_cell_sum_map]
  have hOld : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  change (wpProbability G 0 (N+2)).map (successorFiniteTree^[k] ∘ (fun X => (D.encode X).1)) = _
  rw [←Measure.map_map (hInvariant.iterate k).measurable hOld,D.normalized_tree_law]
  exact (hInvariant.iterate k).map_eq

end WP.V5.CuspOpening
