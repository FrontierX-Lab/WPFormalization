import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartAggregates
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingDiagram

/-! The actual points of a chart image correspond to the original finite
forest charts with their determined angular arrays and marked physical root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding RootPrefixGeometry MeasureTheory Set
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

abbrev AnySideChartKey := Σ s : Shape, Index s

def anySideChartKey {N : ℕ} (u : AnySideChartIndex N) : AnySideChartKey :=
  ⟨anySideChartTargetShape u,anySideChartTargetIndex u⟩

abbrev AnySideInputAngles {N : ℕ} (u : AnySideChartIndex N) :=
  Coordinates u.2.1.shape × (∀ j : BlackPort u.2.1, Coordinates (u.2.2.1 j))

def anySideSourceSeed {N : ℕ} (u : AnySideChartIndex N) (x : AnySideInputAngles u) (z : Triangle) :
    FiniteForestSeed :=
  forestShapeSeed u.2.1 u.2.2.1
    ((x.1, ⟨u.2.2.2,⟨0,interiorDegree_pos _ _⟩,z⟩),x.2)

def anySideAngularReadout {N : ℕ} (u : AnySideChartIndex N) (x : AnySideInputAngles u) :
    FiniteTree :=
  ⟨anySideChartTargetShape u,forestFixedAngularReroot u.2.1 u.2.2.1 u.1.val x⟩

private theorem originalMarkIndex_read (s : Shape) (n : ℕ) (m : Mark s) :
    (afterLeafSuccessorsMark s n m).1 = afterLeafSuccessorsMarkIndex s n m.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cyclicMarkIndex _ (afterLeafSuccessorsMark s n m).1 =
      cyclicMarkIndex _ (afterLeafSuccessorsMarkIndex s n m.1)
    rw [ih]

theorem anySideSourceSeed_readout {N : ℕ} (u : AnySideChartIndex N)
    (x : AnySideInputAngles u) (z : Triangle) :
    let q := (cyclicMarkedCode^[u.1.val]) (fullForestMarkedCode (anySideSourceSeed u x z))
    forgetMark q = anySideAngularReadout u x ∧
      (⟨q.1,q.2.2.1⟩ : AnySideChartKey) = anySideChartKey u := by
  obtain ⟨k,p,a,i⟩ := u
  let m : PatchRootMark p := ⟨i,⟨0,interiorDegree_pos p i⟩,z⟩
  let y : ForestShapeAngles p a := ((x.1,m),x.2)
  have hChart := forestChartReadout_fixed_angles_mark p a k.val y
  change (cyclicMarkedCode^[k.val]) (fullForestMarkedCode (forestShapeSeed p a y)) = _ at hChart
  change forgetMark ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode (forestShapeSeed p a y))) = _
    ∧ (⟨((cyclicMarkedCode^[k.val]) (fullForestMarkedCode (forestShapeSeed p a y))).1,
        ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode (forestShapeSeed p a y))).2.2.1⟩ :
      AnySideChartKey) = _
  rw [hChart]
  refine ⟨rfl,?_⟩
  apply congrArg (Sigma.mk (afterLeafSuccessors (forestFixedShape p a) k.val))
  exact originalMarkIndex_read (forestFixedShape p a) k.val (forestFixedMark p a m)

theorem forestLeafCount_eq_fullForestTree_size (d : FiniteForestSeed) :
    forestLeafCount d = (fullForestTree d).1.numLeaves + 1 := by
  let T := fullForestTree d
  let e := fullForestVertexEquiv d
  let eLeaf := Equiv.subtypeEquiv e (fullForestLeaf d)
  rw [forestLeafCount_eq_card_actual,← Nat.card_congr eLeaf,
    ← Nat.card_congr (actualLeafIndexEquiv T)]
  exact leafIndex_card T.1

theorem anySideChartLeafCount_eq_target {N : ℕ} (u : AnySideChartIndex N) :
    anySideChartLeafCount u = (anySideChartTargetShape u).numLeaves + 1 := by
  let z := triangleSide 0 0
  let x : AnySideInputAngles u := ⟨0,fun _ => 0⟩
  let f := anySideSourceSeed u x z
  have h := forestLeafCount_eq_fullForestTree_size f
  have hTree : forestRerootTree f u.1.val = anySideAngularReadout u x :=
    (forestRerootTree_underlying f u.1.val).symm.trans (anySideSourceSeed_readout u x z).1
  have hCount := congrArg (fun T : FiniteTree => T.1.numLeaves) hTree
  change (afterLeafSuccessors (fullForestTree f).1 u.1.val).numLeaves =
    (anySideChartTargetShape u).numLeaves at hCount
  rw [afterLeafSuccessors_numLeaves] at hCount
  exact h.trans (congrArg (fun n => n+1) hCount)

private theorem strict_rerootAngles (s : Shape) (x : Coordinates s)
    (h : StrictAdmissible 0 s x) (n : ℕ) :
    StrictAdmissible 0 (afterLeafSuccessors s n) (afterLeafSuccessorsCoordinates s n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (successorCoordinates_free_iff _ _).mpr ih

theorem anySideChartImage_subset_strict {N : ℕ} (u : AnySideChartIndex N) :
    anySideChartImage u ⊆ {x | StrictAdmissible 0 (anySideChartTargetShape u) x} := by
  rintro x ⟨y,hy,rfl⟩
  let z := triangleSide 0 0
  let f := anySideSourceSeed u y z
  have h : ForestCellSupport f := ⟨hy.1,fun j => hy.2 j trivial⟩
  have hFree := fullForestTree_strict f h.1 h.2
  have hRoot := strict_rerootAngles _ _ hFree u.1.val
  have hTree : forestRerootTree f u.1.val = anySideAngularReadout u y :=
    (forestRerootTree_underlying f u.1.val).symm.trans (anySideSourceSeed_readout u y z).1
  have hf : StrictAdmissible 0 (forestRerootTree f u.1.val).1
      (forestRerootTree f u.1.val).2 := hRoot
  rw [hTree] at hf
  exact hf

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
