import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryAngularBranching
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedWordConditional

/-! Exact spatial disintegration at the whole original arity-and-red-bit
word, so that the genuine leaf condition keeps all local centering. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

private theorem actualOrdinaryMarkedWord_join_children (t : OrdinaryExplorationTree) :
    let r := ordinaryRootReadout t.val.val
    let m := ordinaryRootDegreeMark r.1
    ordinaryMarkedWordReadout t.val.val = ordinaryJoinMarkedWord m
      (fun i => ordinaryMarkedWordReadout (ordinaryOrderedFiniteChildren m.1 r i)) := by
  intro r m
  rw [ordinaryMarkedWordReadout_eq_throughRoot,ordinaryMarkedForestWords,ordinaryJoinMarkedWord]
  congr 1
  let f (j : OrdinaryRootBlackSlot r.1.1 r.1.2) := ordinaryMarkedWordReadout (r.2.2 j)
  change (ordinaryRootBlackOrder r.1).flatMap f =
    (List.ofFn fun i => ordinaryMarkedWordReadout (ordinaryOrderedFiniteChildren m.1 r i)).flatten
  rw [List.flatMap_def,← List.ofFn_getElem_eq_map]
  congr 1
  apply congrArg List.ofFn
  funext i
  have h : (ordinaryRootBlackOrder r.1).length = m.1 := rfl
  rw [ordinaryOrderedFiniteChildren,dite_eq_left h,ordinaryRootBlackOrderEquiv_apply]
  rfl

private theorem actualOrdinaryMarkedWord_reads_children (t : OrdinaryExplorationTree) :
    let r := ordinaryRootReadout t.val.val
    let m := ordinaryRootDegreeMark r.1
    ∀ i : Fin m.1, ReadsProjectedOffspringWord Prod.fst 1
      (ordinaryMarkedWordReadout (ordinaryOrderedFiniteChildren m.1 r i)) 0 := by
  intro r m i
  have hOrder : (ordinaryRootBlackOrder r.1).length = m.1 := rfl
  let j := ordinaryRootBlackOrderEquiv r.1 (Fin.cast hOrder.symm i)
  obtain ⟨hStrict,hRight,_⟩ := ordinaryRootReadout_child_strict_and_size t j
  let u : OrdinaryExplorationTree := ⟨⟨r.2.2 j,hStrict⟩,hRight⟩
  rw [ordinaryOrderedFiniteChildren, dite_eq_left hOrder]
  change ReadsOffspringWord 1 ((ordinaryMarkedWordReadout u.val.val).map Prod.fst) 0
  rw [ordinaryMarkedWordReadout_map_fst,ordinaryDegreeWordReadout_eq_actual]
  exact actualOrdinaryLexicographicDegreeWord_read u

/-- The full genuine marked preorder fixes its actual root mark and
every one of its complete genuine child words. -/
theorem actualOrdinaryMarkedWord_childShape (t : OrdinaryExplorationTree) (m : ℕ × ℕ)
    (v : Fin m.1 → List (ℕ × ℕ)) (hV : ∀ i, ReadsProjectedOffspringWord Prod.fst 1 (v i) 0) :
    ordinaryMarkedWordReadout t.val.val = ordinaryJoinMarkedWord m v ↔
      let r := ordinaryRootReadout t.val.val
      r ∈ ordinaryRootOffspringMarkSet m ∧
        ∀ i, ordinaryMarkedWordReadout (ordinaryOrderedFiniteChildren m.1 r i) = v i := by
  let r := ordinaryRootReadout t.val.val
  let d := ordinaryRootDegreeMark r.1
  let f (i : Fin d.1) := ordinaryMarkedWordReadout (ordinaryOrderedFiniteChildren d.1 r i)
  change ordinaryMarkedWordReadout t.val.val = ordinaryJoinMarkedWord m v ↔
    d = m ∧ ∀ i, ordinaryMarkedWordReadout (ordinaryOrderedFiniteChildren m.1 r i) = v i
  have hWord : ordinaryMarkedWordReadout t.val.val = ordinaryJoinMarkedWord d f :=
    actualOrdinaryMarkedWord_join_children t
  have hRead : ∀ i, ReadsProjectedOffspringWord Prod.fst 1 (f i) 0 :=
    actualOrdinaryMarkedWord_reads_children t
  rw [hWord]
  constructor
  · intro h
    have hD : m = d := (List.cons.inj h).1.symm
    subst m
    refine ⟨rfl,?_⟩
    have hParsed := ordinaryCompletedProjectedForest_eq_of_flatten_eq
      (arity := Prod.fst) (by simp) (List.cons.inj h).2 ?_ ?_
    · exact fun i => congrFun (List.ofFn_injective hParsed) i
    · intro u hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact hRead i
    · intro u hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact hV i
  · rintro ⟨hD,hF⟩
    subst m
    exact congrArg (ordinaryJoinMarkedWord d) (funext hF)

/-- At a prescribed full genuine marked word, the actual ordered root
spatial vector has exactly its original local marked law, independently
of the actual children restricted to their own full marked words. -/
theorem originalOrdinaryMarkedSpatialRoot_fullWord_factorization (m : ℕ × ℕ)
    (v : Fin m.1 → List (ℕ × ℕ)) (hV : ∀ i, ReadsProjectedOffspringWord Prod.fst 1 (v i) 0) :
    ((criticalTreeMeasure (Real.pi / 2)).restrict
      {t | ordinaryMarkedWordReadout t = ordinaryJoinMarkedWord m v}).map
      (fun t => (ordinaryRootDisplacementVector m.1 (ordinaryRootReadout t),
        ordinaryOrderedFiniteChildren m.1 (ordinaryRootReadout t))) =
    ordinaryMarkedOffspringWeight m • ((actualMarkedOrdinaryDisplacementLaw m).prod
      (Measure.pi fun i : Fin m.1 => (criticalTreeMeasure (Real.pi / 2)).restrict
        {t | ordinaryMarkedWordReadout t = v i})) := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let ν := μ.map ordinaryRootReadout
  let S := ordinaryRootOffspringMarkSet m
  let D := ordinaryRootDisplacementVector m.1
  let A := ordinaryOrderedFiniteChildren m.1
  let F (r : OrdinaryRootForest) := (D r,A r)
  let B (i : Fin m.1) := {t | ordinaryMarkedWordReadout t = v i}
  let E := Set.pi univ B
  let Q := Measure.pi fun _ : Fin m.1 => μ
  let ξ := Measure.pi fun i : Fin m.1 => μ.restrict (B i)
  let η := actualMarkedOrdinaryDisplacementLaw m
  have hS : MeasurableSet S := measurableSet_ordinaryRootOffspringMarkSet m
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun i =>
    measurable_ordinaryMarkedWordReadout (measurableSet_singleton (v i))
  have hD : Measurable D := measurable_ordinaryRootDisplacementVector m.1
  have hA : Measurable A := measurable_ordinaryOrderedFiniteChildren m.1
  have hF : Measurable F := hD.prodMk hA
  have hR : Measurable ordinaryRootReadout := measurable_ordinaryRootReadout
  have hShape : {t | ordinaryMarkedWordReadout t = ordinaryJoinMarkedWord m v} =ᵐ[μ]
      ordinaryRootReadout ⁻¹' (F ⁻¹' (univ ×ˢ E) ∩ S) := by
    filter_upwards [SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2),
      criticalOrdinaryHalf_ae_noRightCubicAngles] with t ht hr
    apply propext
    have h := actualOrdinaryMarkedWord_childShape ⟨⟨t,ht⟩,hr⟩ m v hV
    simpa only [E,B,F,S,A,Set.mem_preimage,Set.mem_inter_iff,Set.mem_prod,Set.mem_univ,
      true_and, Set.mem_univ_pi, Set.mem_ofPred_eq, and_comm] using h
  let _ : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsFiniteMeasure ν := inferInstance
  let _ : IsProbabilityMeasure Q := inferInstance
  let _ : IsFiniteMeasure ((ν.restrict S).map D) := inferInstance
  have hJoint : (ν.restrict S).map F = ((ν.restrict S).map D).prod Q :=
    ordinaryCriticalHalf_markedDisplacements_children_independent m
  have hMass : ν S = ordinaryMarkedOffspringWeight m := ordinaryRootOffspringMarkSet_mass m
  have hLocal : (ν.restrict S).map D = (ν S) • η := by
    by_cases h₀ : ν S = 0
    · rw [Measure.restrict_zero_set h₀,Measure.map_zero,h₀,zero_smul]
    change _ = (ν S) • (((ν S)⁻¹ • ν.restrict S).map D)
    rw [Measure.map_smul _ hD.aemeasurable,smul_smul,ENNReal.mul_inv_cancel h₀
      (measure_ne_top _ _),one_smul]
  change (μ.restrict {t | ordinaryMarkedWordReadout t = ordinaryJoinMarkedWord m v}).map
      (F ∘ ordinaryRootReadout) = _
  rw [Measure.restrict_congr_set hShape,← Measure.map_map hF hR,
    ← Measure.restrict_map hR ((hF (MeasurableSet.univ.prod hE)).inter hS),
    ← Measure.restrict_restrict (hF (MeasurableSet.univ.prod hE)),
    ← Measure.restrict_map hF (MeasurableSet.univ.prod hE),
    hJoint,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_pi_pi,
    hLocal, Measure.prod_smul_left, hMass]

end WP.V5.Brownian.BC.OrdinaryOffspring
