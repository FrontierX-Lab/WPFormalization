import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryTwoTypeSpatialLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialCoordinates

/-! Fixing the true black size leaves the actual ordered root displacement
unchanged at fixed root offspring count. This is the root step of spatial
branching conditional on the entire original black arity word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- The original angular root readout conditioned on its genuine black offspring count. -/
def ordinarySpatialRootDegreeMeasure (k : ℕ) : Measure OrdinaryRootForest :=
  let μ := (criticalTreeMeasure (Real.pi / 2)).map ordinaryRootReadout
  let S := ordinaryRootOffspringCountSet k
  (μ S)⁻¹ • μ.restrict S

private theorem measurable_spatialOrderedChildren (k : ℕ) :
    Measurable (ordinaryOrderedFiniteChildren k) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measurable.of_eval
  intro j
  let R := Coordinates p.1 × ((OrdinaryRootBlackSlot p.1 p.2) → FiniteTree)
  by_cases h : (ordinaryRootBlackOrder p).length = k
  · let i := ordinaryRootBlackOrderEquiv p (Fin.cast h.symm j)
    let F (r : R) : FiniteTree := r.2 i
    have hm : Measurable F := (measurable_pi_apply i).comp measurable_snd
    have he : (fun x : R => ordinaryOrderedFiniteChildren k ⟨p,x⟩ j) = F :=
      funext fun _ => dite_eq_left h
    exact he.symm ▸ hm
  · have he : (fun x : R => ordinaryOrderedFiniteChildren k ⟨p,x⟩ j) = fun _ =>
        (⟨.nil,WP.V5.BC.emptyCoordinates⟩ : FiniteTree) := funext fun _ => dite_eq_right h
    exact he.symm ▸ measurable_const

/-- Any extra restriction determined solely by the actual complete
ordered children weights the local displacement law by its mass. The
spatial vector at fixed offspring count keeps its exact original law. -/
theorem originalOrdinarySpatialRoot_restrict_childEvent (k : ℕ)
    (B : Set (Fin k → FiniteTree)) (hB : MeasurableSet B) :
    ((ordinarySpatialRootDegreeMeasure k).restrict
      (ordinaryOrderedFiniteChildren k ⁻¹' B)).map (ordinaryRootDisplacementVector k) =
      (Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2)) B •
        actualAlternatingDisplacementLaw false k := by
  let μ := ordinarySpatialRootDegreeMeasure k
  let D := ordinaryRootDisplacementVector k
  let A := ordinaryOrderedFiniteChildren k
  let Q := Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2)
  let η := actualAlternatingDisplacementLaw false k
  let F (r : OrdinaryRootForest) := (D r,A r)
  have hD : Measurable D := Measurable.of_eval fun i =>
    (measurable_ordinaryAngularOutgoingLabel (i.val+1)).comp measurable_ordinaryRootPatchReadout
  have hA : Measurable A := measurable_spatialOrderedChildren k
  have hF : Measurable F := hD.prodMk hA
  have hProd : μ.map F = η.prod Q := actualAlternatingDisplacementLaw_typeZero_children k
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let _ : IsProbabilityMeasure Q := inferInstance
  ext U hU
  change ((μ.restrict (A ⁻¹' B)).map D) U = (Q B • η) U
  rw [Measure.map_apply hD hU,Measure.restrict_apply (hD hU)]
  have hEq : D ⁻¹' U ∩ A ⁻¹' B = F ⁻¹' (U ×ˢ B) := rfl
  rw [hEq,← Measure.map_apply hF (hU.prod hB),hProd,Measure.prod_prod,
    Measure.smul_apply,smul_eq_mul,mul_comm]

/-- The genuine black size after specifying the full children of the
original degree-(k) root. -/
def ordinarySpatialRootBlackSize (k : ℕ) (a : Fin k → FiniteTree) : ℕ :=
  1 + ∑ i, (ordinaryDegreeWordReadout (a i)).length

theorem measurable_ordinarySpatialRootBlackSize (k : ℕ) :
    Measurable (ordinarySpatialRootBlackSize k) := by
  unfold ordinarySpatialRootBlackSize
  apply measurable_const.add
  apply Finset.measurable_sum
  intro i hi
  exact (measurable_of_countable List.length).comp
    (measurable_ordinaryDegreeWordReadout.comp (measurable_pi_apply i))

/-- For an actual finite native tree, the original black preorder size
counts its root plus the full sizes of its actual ordered black children. -/
theorem ordinaryDegreeWordReadout_length_eq_spatialRootBlackSize (t : OrdinaryExplorationTree) :
    let r := ordinaryRootReadout t.val.val
    let k := (ordinaryRootBlackOrder r.1).length
    (ordinaryDegreeWordReadout t.val.val).length =
      ordinarySpatialRootBlackSize k (ordinaryOrderedFiniteChildren k r) := by
  intro r k
  rw [ordinaryDegreeWordReadout_eq_throughRoot,ordinaryForestWords]
  change ((ordinaryRootBlackOrder r.1).length ::
      (ordinaryRootBlackOrder r.1).flatMap (fun j => ordinaryDegreeWordReadout (r.2.2 j))).length =
    1 + ∑ i : Fin k, (ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren k r i)).length
  rw [List.length_cons,List.length_flatMap,Nat.add_comm]
  congr 1
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i hi
  have hK : (ordinaryRootBlackOrder r.1).length = k := rfl
  rw [ordinaryOrderedFiniteChildren,dite_eq_left hK,
    ordinaryRootBlackOrderEquiv_apply]
  rfl

/-- At a fixed black size the true spatial root factorization is still
the native degree-specific law, with the multiplicative mass of the
complete children that supply the remaining black vertices. -/
theorem originalOrdinarySpatialRoot_restrict_blackSize (k n : ℕ) :
    ((ordinarySpatialRootDegreeMeasure k).restrict
      {r | ordinarySpatialRootBlackSize k (ordinaryOrderedFiniteChildren k r) = n}).map
        (ordinaryRootDisplacementVector k) =
      (Measure.pi fun _ : Fin k => criticalTreeMeasure (Real.pi / 2))
        {a | ordinarySpatialRootBlackSize k a = n} • actualAlternatingDisplacementLaw false k :=
  originalOrdinarySpatialRoot_restrict_childEvent k _ (measurable_ordinarySpatialRootBlackSize k
    (measurableSet_singleton n))

end WP.V5.Brownian.BC.OrdinaryOffspring
