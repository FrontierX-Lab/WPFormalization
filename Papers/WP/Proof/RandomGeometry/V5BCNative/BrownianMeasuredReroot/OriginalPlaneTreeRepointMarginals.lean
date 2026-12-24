import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientScalar
import Batteries.Tactic.OpenPrivate

/-! The exact exchange involution couples two codes, both with one
independent uniform vertex. We keep the continuous metric in each code. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree
open private uniform_left uniform_push from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePointClockLaw

private instance spatialVertexFintype (t : BinaryTree (Fin 3)) :
    Fintype (PlaneSpatialVertex t 0) := by
  classical
  let l := (originalPlaneSpatialContour t 0).map (fun d => (d.visit.source, d.sourceLabel))
  exact Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)

private instance signedNonempty (m : ℕ) : Nonempty (SignedPlaneTree m) :=
  ⟨(uniformPlaneLabelledTree m).support_nonempty.choose, false⟩

private instance pairNonempty (m : ℕ) : Nonempty (PairSample m) := by
  let q := Classical.choice (signedNonempty m)
  exact ⟨⟨q, none, none⟩⟩

private theorem push_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) :
    (PMF.uniformOfFintype (A × A)).map (e ∘ Prod.fst) = PMF.uniformOfFintype B := by
  rw [← PMF.map_comp, uniform_left, uniform_push]

variable {m : ℕ} (hm : 0 < m)

include hm in
private theorem unsigned_marginal {A : Type}
    (f : ∀ q : PlaneLabelledTree m, PlaneTreePoint q × PlaneTreePoint q → A) :
    (PMF.uniformOfFintype (PairSample m)).map (fun x => f x.1.1 x.2) =
      (uniformPlaneLabelledTree m).bind (fun q => (uniformVertexPair q).map (f q)) := by
  rw [uniformSigma_eq_uniformFibreBind (fun s : SignedPlaneTree m => s.Point × s.Point)
    _ (pair_card hm), PMF.map_bind, ← uniformSigned_fst, PMF.bind_map]
  simp only [uniformFibre, PMF.map_comp]
  rfl

abbrev Input (n : ℕ) := PairSample (n + 1)
abbrev Observation := ((C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ)) × I

variable (n : ℕ)

def index (x : Input n) := (pointIndexEquiv (Nat.succ_pos n) x.1.1).symm x.2.1

def observe (x : Input n) : Observation :=
  (planeTriple (Nat.succ_pos n) x.1.1, rankTime (n + 2) (index n x))

def pair (x : Input n) : Observation × Observation :=
  (observe n x, observe n (exchangeEquiv (Nat.succ_pos n) x))

def pmf : PMF (Observation × Observation) := (PMF.uniformOfFintype (Input n)).map (pair n)

def law : ProbabilityMeasure (Observation × Observation) :=
  ⟨(pmf n).toMeasure, inferInstance⟩

private theorem observe_law :
    (PMF.uniformOfFintype (Input n)).map (observe n) = (markedPMF n).map Prod.fst := by
  let h := Nat.succ_pos n
  let f := fun (q : PlaneLabelledTree (n + 1)) => Prod.fst ∘ markedData n q
  let g := fun (q : PlaneLabelledTree (n + 1)) =>
    f q ∘ (pointIndexEquiv h q).symm ∘ (Prod.fst : PlaneTreePoint q × PlaneTreePoint q → _)
  refine (unsigned_marginal h g).trans ?_
  rw [markedPMF, PMF.map_bind]
  refine congrArg (fun a => (uniformPlaneLabelledTree (n + 1)).bind a) (funext fun q => ?_)
  rw [PMF.map_comp]
  unfold uniformVertexPair g
  rw [← PMF.map_comp, push_fst]

theorem law_fst : (law n).map Prod.fst =
    (planeTripleLaw n).prod (rankTimeLaw (n + 2)) := by
  rw [← markedLaw_fst]
  apply ProbabilityMeasure.toMeasure_injective
  change (pmf n).toMeasure.map Prod.fst = (markedPMF n).toMeasure.map Prod.fst
  rw [PMF.toMeasure_map _ _ measurable_fst, PMF.toMeasure_map _ _ measurable_fst,
    pmf, PMF.map_comp, ← observe_law]
  rfl

theorem law_snd : (law n).map Prod.snd =
    (planeTripleLaw n).prod (rankTimeLaw (n + 2)) := by
  rw [← law_fst]
  apply ProbabilityMeasure.toMeasure_injective
  change (pmf n).toMeasure.map Prod.snd = (pmf n).toMeasure.map Prod.fst
  rw [PMF.toMeasure_map _ _ measurable_snd, PMF.toMeasure_map _ _ measurable_fst,
    pmf, PMF.map_comp, PMF.map_comp]
  apply congrArg PMF.toMeasure
  change (PMF.uniformOfFintype (Input n)).map (observe n ∘ exchangeEquiv (Nat.succ_pos n)) =
    (PMF.uniformOfFintype (Input n)).map (observe n)
  rw [← PMF.map_comp, uniform_map_swap]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
