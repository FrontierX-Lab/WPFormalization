import Papers.WP.Proof.Local.MarkedSpatialProduct
import Papers.WP.Proof.Local.MarkedSpatialShape
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedSpatialBranching

/-! Exact joint displacement tests given the entire marked word.
Functions may vary with the address and may use the full vector at a
vertex, so sibling slots are never split into independent displacements. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

abbrev LocalDisplacementTest :=
  List ℕ → (m : ℕ × ℕ) → (Fin m.1 → ℝ) → ℂ

def MarkedSpatialShape.test (f : LocalDisplacementTest) :
    MarkedSpatialShape → List ℕ → FiniteTree → ℂ
  | .node m q, a, t =>
      let r := ordinaryRootReadout t
      f a m (ordinaryRootDisplacementVector m.1 r) *
        ∏ i, (q i).test f (a ++ [i.val]) (ordinaryOrderedFiniteChildren m.1 r i)

def MarkedSpatialShape.mean (f : LocalDisplacementTest) : MarkedSpatialShape → List ℕ → ℂ
  | .node m q, a =>
      (∫ v, f a m v ∂actualMarkedOrdinaryDisplacementLaw m) *
        ∏ i, (q i).mean f (a ++ [i.val])

theorem MarkedSpatialShape.test_measurable (f : LocalDisplacementTest)
    (hf : ∀ a m, Measurable (f a m)) (s : MarkedSpatialShape) (a : List ℕ) :
    Measurable (s.test f a) := by
  induction s generalizing a with
  | node m q ih =>
    have hd := (measurable_ordinaryRootDisplacementVector m.1).comp measurable_ordinaryRootReadout
    have hc := (measurable_ordinaryOrderedFiniteChildren m.1).comp measurable_ordinaryRootReadout
    simp only [test]
    refine ((hf a m).comp hd).mul (Finset.measurable_prod _ fun i _ => ?_)
    exact (ih i _).comp ((measurable_pi_apply i).comp hc)

def markedTreeMass (s : MarkedSpatialShape) : Measure FiniteTree :=
  (criticalTreeMeasure (Real.pi / 2)).restrict {t | ordinaryMarkedWordReadout t = s.code}

theorem markedTreeMass_finite (s : MarkedSpatialShape) : IsFiniteMeasure (markedTreeMass s) := by
  let : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  unfold markedTreeMass
  infer_instance

theorem markedTreeMass_univ (s : MarkedSpatialShape) :
    markedTreeMass s univ = originalOrdinaryMarkedWordLaw {s.code} := by
  rw [markedTreeMass,Measure.restrict_apply_univ,originalOrdinaryMarkedWordLaw,
    Measure.map_apply measurable_ordinaryMarkedWordReadout (measurableSet_singleton _)]
  rfl

theorem MarkedSpatialShape.test_integral (f : LocalDisplacementTest)
    (hf : ∀ a m, Measurable (f a m)) (s : MarkedSpatialShape) (a : List ℕ) :
    (∫ t, s.test f a t ∂markedTreeMass s) =
      (originalOrdinaryMarkedWordLaw {s.code}).toReal • s.mean f a := by
  induction s generalizing a with
  | node m q ih =>
    rw [MarkedSpatialShape.mass]
    by_cases h : ordinaryMarkedOffspringWeight m = 0
    · have hz : markedTreeMass (.node m q) = 0 := by
        apply Measure.measure_univ_eq_zero.mp
        rw [markedTreeMass_univ,MarkedSpatialShape.mass,h,zero_mul]
      rw [hz,integral_zero_measure,h,zero_mul,ENNReal.toReal_zero,zero_smul]
    let ν := actualMarkedOrdinaryDisplacementLaw m
    let Q (i : Fin m.1) := markedTreeMass (q i)
    let P := markedTreeMass (.node m q)
    let : IsProbabilityMeasure ν := actualMarkedOrdinaryDisplacementLaw_isProbability m h
    let : ∀ i, IsFiniteMeasure (Q i) := fun i => markedTreeMass_finite _
    let F (t : FiniteTree) := (ordinaryRootDisplacementVector m.1 (ordinaryRootReadout t),
      ordinaryOrderedFiniteChildren m.1 (ordinaryRootReadout t))
    have hF : Measurable F :=
      ((measurable_ordinaryRootDisplacementVector m.1).prodMk
        (measurable_ordinaryOrderedFiniteChildren m.1)).comp measurable_ordinaryRootReadout
    have hLaw : P.map F = ordinaryMarkedOffspringWeight m • ν.prod (Measure.pi Q) :=
      originalOrdinaryMarkedSpatialRoot_fullWord_factorization m (fun i => (q i).code)
        (fun i => (q i).complete)
    have ht := spatial_product_integral P ν Q _ F hF hLaw (f a m) (hf a m)
      (fun i => (q i).test f (a ++ [i.val])) (fun i => (q i).test_measurable f hf _)
    refine ht.trans ?_
    dsimp only [Q]
    simp_rw [ih]
    rw [mean,ENNReal.toReal_mul,ENNReal.toReal_prod]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_prod,Finset.prod_mul_distrib]
    ring

end WP.V5.Brownian.BC.OrdinaryOffspring
