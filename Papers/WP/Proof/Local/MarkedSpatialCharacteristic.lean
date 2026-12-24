import Papers.WP.Proof.Local.MarkedSpatialLeaf
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialShapeReadout

/-! The actual characteristic function for any finite family of black
rank paths factors over the vertices of the entire marked tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def MarkedSpatialShape.cylinder : MarkedSpatialShape → OrdinarySpatialCylinder
  | .node m q => .node (k := m.1) (fun _ => 1) measurable_const (fun i => (q i).cylinder)

theorem MarkedSpatialShape.cylinder_word (s : MarkedSpatialShape) :
    s.cylinder.word = s.code.map Prod.fst := by
  induction s with
  | node m q ih =>
    simp only [cylinder,word,ordinaryJoinDegreeWord,code,ordinaryJoinMarkedWord,
      List.map_cons,List.map_flatten,List.map_ofFn,Function.comp_def,ih]

variable {J : Type} [Fintype J]

def markedPathTail (p : J → List ℕ) (a : List ℕ) : J → List ℕ :=
  a.foldl (fun q i j => ordinarySpatialBranchSuffix i (q j)) p

def markedPathTest (b : J → ℝ) (p : J → List ℕ) : LocalDisplacementTest :=
  fun a m => pathCharacteristicTest b (markedPathTail p a) m.1

theorem measurable_markedPathTest (b : J → ℝ) (p : J → List ℕ)
    (a : List ℕ) (m : ℕ × ℕ) : Measurable (markedPathTest b p a m) :=
  measurable_pathCharacteristicTest _ _ _

theorem MarkedSpatialShape.probe (s : MarkedSpatialShape) (b : J → ℝ)
    (p : J → List ℕ) (a : List ℕ) (t : FiniteTree) :
    s.test (markedPathTest b p) a t =
      (s.cylinder.pathCharacteristicProbe b (markedPathTail p a)).read t := by
  induction s generalizing a t with
  | node m q ih =>
    simp only [test,cylinder,pathCharacteristicProbe,OrdinarySpatialCylinder.read,ih,
      markedPathTest,markedPathTail,
      List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem MarkedSpatialShape.test_on_code (s : MarkedSpatialShape) (b : J → ℝ)
    (p : J → List ℕ) (t : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout t.val.val = s.code) :
    s.test (markedPathTest b p) [] t.val.val =
      Complex.exp (Complex.I * (pathLinearCombination b p t.val.val : ℂ)) := by
  rw [s.probe]
  exact pathCharacteristicProbe_read s.cylinder b p t (by
    rw [s.cylinder_word,← h,ordinaryMarkedWordReadout_map_fst])

theorem MarkedSpatialShape.characteristic_integral (s : MarkedSpatialShape) (m : ℕ)
    (b : J → ℝ) (p : J → List ℕ) :
    (∫ t in {t | ordinaryMarkedWordReadout t = s.code},
        Complex.exp (Complex.I * (pathLinearCombination b p t : ℂ))
        ∂ChildLaw.conditionedChild m) =
      (ChildLaw.conditionedChild m).real {t | ordinaryMarkedWordReadout t = s.code} •
        s.mean (markedPathTest b p) [] := by
  refine Eq.trans ?_ (s.leaf_integral m _ (measurable_markedPathTest b p) [])
  apply integral_congr_ae
  obtain ⟨c,hc⟩ := s.leaf_slice m
  rw [hc]
  apply Measure.ae_smul_measure
  have hE : MeasurableSet {t | ordinaryMarkedWordReadout t = s.code} :=
    measurable_ordinaryMarkedWordReadout (measurableSet_singleton _)
  unfold markedTreeMass
  filter_upwards [ae_restrict_mem hE,
    ae_restrict_of_ae (SourceConstruction.criticalTreeMeasure_ae_strict (Real.pi / 2)),
    ae_restrict_of_ae criticalOrdinaryHalf_ae_noRightCubicAngles] with t ht hs hr
  exact (s.test_on_code b p ⟨⟨t,hs⟩,hr⟩ ht).symm

end WP.V5.Brownian.BC.OrdinaryOffspring
