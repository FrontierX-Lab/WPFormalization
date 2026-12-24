import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryTwoTypeSpatialLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialCoordinates
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryWordAtoms
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.L2Space

/-! Deterministic original rank addresses and local tests for a complete
ordinary spatial shape, together with the local moments used for marked tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- The original vector of black-child angular increments is measurable. -/
theorem measurable_ordinarySpatialRootDisplacement (k : ℕ) :
    Measurable (ordinaryRootDisplacementVector k) :=
  Measurable.of_eval fun i =>
    (measurable_ordinaryAngularOutgoingLabel (i.val + 1)).comp measurable_ordinaryRootPatchReadout

/-- The original complete black child trees, enumerated by physical rank, are measurable. -/
theorem measurable_spatialOrderedChildren (k : ℕ) :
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

private theorem actualOrdinaryDegreeWord_join_children (t : OrdinaryExplorationTree) :
    let r := ordinaryRootReadout t.val.val
    let k := (ordinaryRootBlackOrder r.1).length
    ordinaryDegreeWordReadout t.val.val = ordinaryJoinDegreeWord k
      (fun i => ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren k r i)) := by
  intro r k
  rw [ordinaryDegreeWordReadout_eq_throughRoot,ordinaryForestWords,ordinaryJoinDegreeWord]
  congr 1
  let f (j : OrdinaryRootBlackSlot r.1.1 r.1.2) := ordinaryDegreeWordReadout (r.2.2 j)
  change (ordinaryRootBlackOrder r.1).flatMap f =
    (List.ofFn fun i => ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren k r i)).flatten
  rw [List.flatMap_def,← List.ofFn_getElem_eq_map]
  congr 1
  apply congrArg List.ofFn
  funext i
  have hK : (ordinaryRootBlackOrder r.1).length = k := rfl
  rw [ordinaryOrderedFiniteChildren,dite_eq_left hK,ordinaryRootBlackOrderEquiv_apply]
  rfl

private theorem actualOrdinaryDegreeWord_read_children (t : OrdinaryExplorationTree) :
    let r := ordinaryRootReadout t.val.val
    let k := (ordinaryRootBlackOrder r.1).length
    ∀ i : Fin k, ReadsOffspringWord 1
      (ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren k r i)) 0 := by
  intro r k i
  have hK : (ordinaryRootBlackOrder r.1).length = k := rfl
  let j := ordinaryRootBlackOrderEquiv r.1 (Fin.cast hK.symm i)
  obtain ⟨hStrict,hRight,_⟩ := ordinaryRootReadout_child_strict_and_size t j
  let y : OrdinaryExplorationTree := ⟨⟨r.2.2 j,hStrict⟩,hRight⟩
  rw [ordinaryOrderedFiniteChildren,dite_eq_left hK]
  change ReadsOffspringWord 1 (ordinaryDegreeWordReadout y.val.val) 0
  rw [ordinaryDegreeWordReadout_eq_actual]
  exact actualOrdinaryLexicographicDegreeWord_read y

/-- A genuine complete black word specifies each actual child word and
the root arity, without further angular restrictions. -/
theorem actualOrdinaryDegreeWord_childShape (t' : OrdinaryExplorationTree) (k : ℕ)
    (v : Fin k → List ℕ) (hV : ∀ i, ReadsOffspringWord 1 (v i) 0) :
    ordinaryDegreeWordReadout t'.val.val = ordinaryJoinDegreeWord k v ↔
      let r := ordinaryRootReadout t'.val.val
      r ∈ ordinaryRootOffspringCountSet k ∧
        ∀ i, ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren k r i) = v i := by
  let t := t'.val.val
  let r := ordinaryRootReadout t
  let d := (ordinaryRootBlackOrder r.1).length
  let f (i : Fin d) := ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren d r i)
  change ordinaryDegreeWordReadout t = ordinaryJoinDegreeWord k v ↔
    d = k ∧ ∀ i, ordinaryDegreeWordReadout (ordinaryOrderedFiniteChildren k r i) = v i
  have hWord : ordinaryDegreeWordReadout t = ordinaryJoinDegreeWord d f :=
    actualOrdinaryDegreeWord_join_children t'
  have hRead : ∀ i, ReadsOffspringWord 1 (f i) 0 :=
    actualOrdinaryDegreeWord_read_children t'
  rw [hWord]
  constructor
  · intro h
    have hD : k = d := (List.cons.inj h).1.symm
    subst k
    refine ⟨rfl,?_⟩
    have hParsed := ordinaryCompletedForest_eq_of_flatten_eq (by simp)
      (List.cons.inj h).2 ?_ ?_
    · exact fun i => congrFun (List.ofFn_injective hParsed) i
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact hRead i
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact hV i
  · rintro ⟨hD,hF⟩
    subst k
    exact congrArg (ordinaryJoinDegreeWord d) (funext hF)

/-- Every actual fixed-arity outgoing coordinate has the required
fifth moment under the joint displacement vector law. -/
theorem actualOrdinaryRootDisplacement_memLp_five (k : ℕ) (i : Fin k) :
    MemLp (fun x : Fin k → ℝ => x i) 5 (actualAlternatingDisplacementLaw false k) := by
  let η := actualAlternatingDisplacementLaw false k
  let q (x : Fin k → ℝ) := x i
  let ηi := η.map q
  have hq : Measurable q := measurable_pi_apply i
  obtain ⟨C,hC,hBound⟩ := actualAlternatingDisplacementLaw_marginal_fifthMoment
  have hF : Measurable (fun x : ℝ => ENNReal.ofReal (|x|^5)) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.pow 5).measurable
  have hM : (∫⁻ x, ENNReal.ofReal (|q x|^5) ∂η) < ∞ := by
    rw [← lintegral_map hF hq]
    exact lt_of_le_of_lt (hBound false k i)
      (ENNReal.mul_lt_top hC.lt_top (ENNReal.pow_lt_top ((ENNReal.natCast_ne_top _).lt_top)))
  rw [memLp_iff,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
    hq.aestronglyMeasurable]
  have hReal : ENNReal.toReal 5 = (5 : ℝ) := by norm_num
  rw [hReal]
  simp only [Real.enorm_eq_ofReal_abs,show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast,← ENNReal.ofReal_pow (abs_nonneg _)]
  exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) hM.ne).lt_top

/-- A local measurable test at each original black parent of a specified
complete shape, including all of a parent's outgoing slots together. -/
inductive OrdinarySpatialCylinder
  | node {k : ℕ} (test : (Fin k → ℝ) → ℂ) (hMeas : Measurable test)
      (children : Fin k → OrdinarySpatialCylinder)

namespace OrdinarySpatialCylinder

/-- The original finite black word prescribed by a cylinder. -/
def word : OrdinarySpatialCylinder → List ℕ
  | .node (k := k) _ _ children => ordinaryJoinDegreeWord k (fun i => (children i).word)

/-- Product of the cylinder tests, reading the actual vectors in their
original black offspring order. -/
def read : OrdinarySpatialCylinder → FiniteTree → ℂ
  | .node (k := k) f _ children, t =>
      let r := ordinaryRootReadout t
      f (ordinaryRootDisplacementVector k r) *
        ∏ i, (children i).read (ordinaryOrderedFiniteChildren k r i)

private theorem reads_complete_forest (u : List (List ℕ))
    (h : ∀ v ∈ u, ReadsOffspringWord 1 v 0) :
    ReadsOffspringWord u.length u.flatten 0 := by
  induction u with
  | nil => exact .empty 0
  | cons v vs ih =>
    have hv : ReadsOffspringWord (vs.length + 1) v vs.length := by
      have hAdd := (h v List.mem_cons_self).addPending vs.length
      rwa [Nat.add_comm 1,Nat.zero_add] at hAdd
    exact hv.append (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem word_reads (φ : OrdinarySpatialCylinder) : ReadsOffspringWord 1 φ.word 0 := by
  induction φ with
  | @node k f hf children ih =>
    let u := List.ofFn fun i => (children i).word
    have hAll (v : List ℕ) (hv : v ∈ u) : ReadsOffspringWord 1 v 0 := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact ih i
    have h := reads_complete_forest u hAll
    change ReadsOffspringWord (0+1) (k :: u.flatten) 0
    apply ReadsOffspringWord.step
    simpa only [u,List.length_ofFn,Nat.zero_add] using h

theorem measurable_read (φ : OrdinarySpatialCylinder) : Measurable φ.read := by
  induction φ with
  | @node k f hf children ih =>
    let R := ordinaryRootReadout
    let D := ordinaryRootDisplacementVector k
    let A := ordinaryOrderedFiniteChildren k
    change Measurable fun t => f (D (R t)) * ∏ i, (children i).read (A (R t) i)
    have hD := (measurable_ordinarySpatialRootDisplacement k).comp measurable_ordinaryRootReadout
    apply (hf.comp hD).mul
    exact Finset.measurable_prod _ (fun i _ => (ih i).comp (((measurable_pi_apply i).comp
      (measurable_spatialOrderedChildren k)).comp measurable_ordinaryRootReadout))

end OrdinarySpatialCylinder

/-- The path below child rank (j) if the original path takes that child.
An empty output contributes zero to a descendant label. -/
def ordinarySpatialBranchSuffix (j : ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: p => if i = j then p else []

/-- The first actual child increment selected by the rank address. -/
def ordinarySpatialFirstEdge {k : ℕ} (x : Fin k → ℝ) : List ℕ → ℝ
  | [] => 0
  | j :: _ => if hj : j < k then x ⟨j,hj⟩ else 0

/-- Accumulate the actual outgoing angular labels along an ordinary
black-rank address in the genuine finite tree. -/
def ordinarySpatialRankLabel : List ℕ → FiniteTree → ℝ
  | [], _ => 0
  | j :: p, t =>
    let r := ordinaryRootReadout t
    let k := (ordinaryRootBlackOrder r.1).length
    if hj : j < k then ordinaryRootDisplacementVector k r ⟨j,hj⟩ +
      ordinarySpatialRankLabel p (ordinaryOrderedFiniteChildren k r ⟨j,hj⟩)
    else 0

theorem measurable_ordinarySpatialRankLabel (p : List ℕ) :
    Measurable (ordinarySpatialRankLabel p) := by
  induction p with
  | nil => exact measurable_const
  | cons j p ih =>
    let F (r : OrdinaryRootForest) : ℝ :=
      let k := (ordinaryRootBlackOrder r.1).length
      if hj : j < k then ordinaryRootDisplacementVector k r ⟨j,hj⟩ +
        ordinarySpatialRankLabel p (ordinaryOrderedFiniteChildren k r ⟨j,hj⟩)
      else 0
    change Measurable (F ∘ ordinaryRootReadout)
    refine Measurable.comp ?_ measurable_ordinaryRootReadout
    apply WP.V5.BC.measurable_sigma_sections
    intro b
    let k := (ordinaryRootBlackOrder b).length
    let C := Coordinates b.1 × (OrdinaryRootBlackSlot b.1 b.2 → FiniteTree)
    change Measurable (fun v : C =>
      if hj : j < k then ordinaryRootDisplacementVector k ⟨b,v⟩ ⟨j,hj⟩ +
        ordinarySpatialRankLabel p (ordinaryOrderedFiniteChildren k ⟨b,v⟩ ⟨j,hj⟩)
      else 0)
    by_cases hj : j < k
    · let i : Fin k := ⟨j,hj⟩
      have hInc : Measurable (fun v : C => (⟨b,v⟩ : OrdinaryRootForest)) :=
        WP.V5.BC.measurable_sigma_inclusion b
      have hD : Measurable (fun v : C => ordinaryRootDisplacementVector k ⟨b,v⟩ i) :=
        (measurable_pi_apply i).comp ((measurable_ordinarySpatialRootDisplacement k).comp hInc)
      have hA : Measurable (fun v : C => ordinaryOrderedFiniteChildren k ⟨b,v⟩ i) :=
        (measurable_pi_apply i).comp ((measurable_spatialOrderedChildren k).comp hInc)
      simp only [dite_eq_left hj]
      change Measurable ((fun v : C => ordinaryRootDisplacementVector k ⟨b,v⟩ i) +
        (fun v : C => ordinarySpatialRankLabel p (ordinaryOrderedFiniteChildren k ⟨b,v⟩ i)))
      exact hD.add (ih.comp hA)
    · simpa only [dite_eq_right hj] using
        (measurable_const : Measurable (fun _ : C => (0 : ℝ)))

private theorem ordinarySpatialRankLabel_oneStep (t : FiniteTree) (k : ℕ)
    (hk : (ordinaryRootBlackOrder (ordinaryRootReadout t).1).length = k) (p : List ℕ) :
    let r := ordinaryRootReadout t
    ordinarySpatialRankLabel p t =
      ordinarySpatialFirstEdge (ordinaryRootDisplacementVector k r) p +
        ∑ i : Fin k, ordinarySpatialRankLabel (ordinarySpatialBranchSuffix i.val p)
          (ordinaryOrderedFiniteChildren k r i) := by
  intro r
  subst k
  rcases p with _ | ⟨j,p⟩
  · simp [ordinarySpatialRankLabel,ordinarySpatialFirstEdge,ordinarySpatialBranchSuffix]
  by_cases hj : j < (ordinaryRootBlackOrder r.1).length
  · let i : Fin (ordinaryRootBlackOrder r.1).length := ⟨j,hj⟩
    have hSum :
        (∑ s : Fin (ordinaryRootBlackOrder r.1).length,
          ordinarySpatialRankLabel (ordinarySpatialBranchSuffix s.val (j :: p))
            (ordinaryOrderedFiniteChildren _ r s)) =
        ordinarySpatialRankLabel p (ordinaryOrderedFiniteChildren _ r i) := by
      rw [Finset.sum_eq_single i]
      · simp [ordinarySpatialBranchSuffix,i]
      · intro s _ hs
        have h : j ≠ s.val := fun he => hs (Fin.ext he.symm)
        simp [ordinarySpatialBranchSuffix,ordinarySpatialRankLabel,h]
      · simp
    rw [hSum]
    have hj' : j < (ordinaryRootBlackOrder (ordinaryRootReadout t).1).length := hj
    simp only [ordinarySpatialRankLabel,ordinarySpatialFirstEdge,dite_eq_left hj']
    rfl
  · have hj' : ¬ j < (ordinaryRootBlackOrder (ordinaryRootReadout t).1).length := hj
    have h (i : Fin (ordinaryRootBlackOrder (ordinaryRootReadout t).1).length) : j ≠ i.val :=
      fun he => hj' (he.symm ▸ i.isLt)
    simp [ordinarySpatialRankLabel,ordinarySpatialFirstEdge,ordinarySpatialBranchSuffix,hj',h]

namespace OrdinarySpatialCylinder

variable {J : Type*} [Fintype J]

/-- A finite real linear combination of actual black-rank path labels. -/
def pathLinearCombination (a : J → ℝ) (paths : J → List ℕ) (t : FiniteTree) : ℝ :=
  ∑ j, a j * ordinarySpatialRankLabel (paths j) t

/-- The contribution of the visited outgoing slots at one actual parent. -/
def pathFirstEdges (a : J → ℝ) (paths : J → List ℕ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ j, a j * ordinarySpatialFirstEdge x (paths j)

private theorem pathLinearCombination_step (a : J → ℝ) (paths : J → List ℕ) (t : FiniteTree)
    (k : ℕ) (hk : (ordinaryRootBlackOrder (ordinaryRootReadout t).1).length = k) :
    let r := ordinaryRootReadout t
    pathLinearCombination a paths t = pathFirstEdges a paths (ordinaryRootDisplacementVector k r)
      + ∑ i : Fin k, pathLinearCombination a
          (fun j => ordinarySpatialBranchSuffix i.val (paths j))
          (ordinaryOrderedFiniteChildren k r i) := by
  intro r
  unfold pathLinearCombination pathFirstEdges
  calc
    (∑ j, a j * ordinarySpatialRankLabel (paths j) t) =
        ∑ j, (a j * ordinarySpatialFirstEdge (ordinaryRootDisplacementVector k r) (paths j) +
          ∑ i : Fin k, a j * ordinarySpatialRankLabel
            (ordinarySpatialBranchSuffix i.val (paths j))
            (ordinaryOrderedFiniteChildren k r i)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ordinarySpatialRankLabel_oneStep t k hk,mul_add,Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm

theorem measurable_pathFirstEdges (a : J → ℝ) (paths : J → List ℕ) (k : ℕ) :
    Measurable (pathFirstEdges a paths : (Fin k → ℝ) → ℝ) := by
  apply Finset.measurable_sum
  intro j _
  apply measurable_const.mul
  cases paths j with
  | nil => exact measurable_const
  | cons i p =>
    by_cases hi : i < k
    · simp only [ordinarySpatialFirstEdge,dite_eq_left hi]
      exact measurable_pi_apply (⟨i,hi⟩ : Fin k)
    · simp only [ordinarySpatialFirstEdge,dite_eq_right hi]
      exact measurable_const

/-- The characteristic test of the joint scalar contribution at one genuine parent. -/
def pathCharacteristicTest (a : J → ℝ) (p : J → List ℕ) (k : ℕ)
    (v : Fin k → ℝ) : ℂ :=
  Complex.exp (Complex.I * (pathFirstEdges a p v : ℂ))

theorem measurable_pathCharacteristicTest (a : J → ℝ) (p : J → List ℕ) (k : ℕ) :
    Measurable (pathCharacteristicTest a p k) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_pathFirstEdges a p k)))

/-- The same true shape with its test at each parent replaced by the
joint characteristic test of all selected paths passing through it. -/
def pathCharacteristicProbe (φ : OrdinarySpatialCylinder) (a : J → ℝ)
    (p : J → List ℕ) : OrdinarySpatialCylinder :=
  match φ with
  | .node (k := k) _ _ children =>
    .node (pathCharacteristicTest a p k) (measurable_pathCharacteristicTest a p k)
      (fun i => pathCharacteristicProbe (children i) a
        (fun j => ordinarySpatialBranchSuffix i.val (p j)))

theorem pathCharacteristicProbe_word (φ : OrdinarySpatialCylinder) (a : J → ℝ)
    (p : J → List ℕ) : (φ.pathCharacteristicProbe a p).word = φ.word := by
  induction φ generalizing p with
  | @node k f hf children ih =>
    change ordinaryJoinDegreeWord k (fun i => ((children i).pathCharacteristicProbe a _).word) =
      ordinaryJoinDegreeWord k (fun i => (children i).word)
    exact congrArg (ordinaryJoinDegreeWord k) (funext fun i => ih i _)

theorem pathCharacteristicProbe_read (φ : OrdinarySpatialCylinder) (a : J → ℝ)
    (p : J → List ℕ) (t : OrdinaryExplorationTree)
    (ht : ordinaryDegreeWordReadout t.val.val = φ.word) :
    (φ.pathCharacteristicProbe a p).read t.val.val =
      Complex.exp (Complex.I * (pathLinearCombination a p t.val.val : ℂ)) := by
  induction φ generalizing p t with
  | @node k f hf children ih =>
    let r := ordinaryRootReadout t.val.val
    let A := ordinaryOrderedFiniteChildren k r
    let q (i : Fin k) (j : J) := ordinarySpatialBranchSuffix i.val (p j)
    obtain ⟨hk,hWords⟩ := (actualOrdinaryDegreeWord_childShape t k
      (fun i => (children i).word) (fun i => (children i).word_reads)).mp ht
    have hK : (ordinaryRootBlackOrder r.1).length = k := hk
    have hChild (i : Fin k) :
        ((children i).pathCharacteristicProbe a (q i)).read (A i) =
          Complex.exp (Complex.I * (pathLinearCombination a (q i) (A i) : ℂ)) := by
      let s := ordinaryRootBlackOrderEquiv r.1 (Fin.cast hK.symm i)
      obtain ⟨hStrict,hAngles,_⟩ := ordinaryRootReadout_child_strict_and_size t s
      let c : OrdinaryExplorationTree := ⟨⟨r.2.2 s,hStrict⟩,hAngles⟩
      have hC : A i = c.val.val := by
        unfold A ordinaryOrderedFiniteChildren
        exact dite_eq_left hK
      rw [hC]
      exact ih i (q i) c (hC ▸ hWords i)
    change pathCharacteristicTest a p k (ordinaryRootDisplacementVector k r) *
      (∏ i, ((children i).pathCharacteristicProbe a (q i)).read (A i)) = _
    simp_rw [hChild]
    rw [pathLinearCombination_step a p t.val.val k hK]
    simp only [pathCharacteristicTest,Complex.ofReal_add,Complex.ofReal_sum,mul_add,
      Finset.mul_sum,Complex.exp_add,Complex.exp_sum]
    rfl

/-- A finite linear combination of genuine outgoing slots retains
their common fifth-moment integrability. -/
theorem pathFirstEdges_memLp_five (a : J → ℝ) (paths : J → List ℕ) (k : ℕ)
    (μ : Measure (Fin k → ℝ))
    (hSlot : ∀ i : Fin k, MemLp (fun x : Fin k → ℝ => x i) 5 μ) :
    MemLp (pathFirstEdges a paths) 5 μ := by
  unfold pathFirstEdges
  apply memLp_finsetSum
  intro j _
  cases paths j with
  | nil => simp [ordinarySpatialFirstEdge]
  | cons i p =>
    by_cases hi : i < k
    · have hm := (hSlot ⟨i,hi⟩).const_smul (a j)
      change MemLp (fun v : Fin k → ℝ => a j * v ⟨i,hi⟩) 5 μ at hm
      simpa only [ordinarySpatialFirstEdge,dite_eq_left hi] using hm
    · simp [ordinarySpatialFirstEdge,hi]

/-- Each local linear combination is centered whenever every true
outgoing marginal at that parent is centered. -/
theorem pathFirstEdges_integral_zero (a : J → ℝ) (paths : J → List ℕ) (k : ℕ)
    (η : Measure (Fin k → ℝ))
    (hMom : ∀ i : Fin k, Integrable (fun x : Fin k → ℝ => x i) η)
    (hCenter : ∀ i : Fin k, (∫ v : Fin k → ℝ, v i ∂η) = 0) :
    (∫ v : Fin k → ℝ, pathFirstEdges a paths v ∂η) = 0 := by
  have h (j : J) : (∫ v : Fin k → ℝ, ordinarySpatialFirstEdge v (paths j) ∂η) = 0 := by
    cases paths j with
    | nil => simp [ordinarySpatialFirstEdge]
    | cons i p =>
      by_cases hi : i < k
      · simpa only [ordinarySpatialFirstEdge,dite_eq_left hi] using hCenter ⟨i,hi⟩
      · simp [ordinarySpatialFirstEdge,hi]
  have hInt (j : J) :
      Integrable (fun v : Fin k → ℝ => a j * ordinarySpatialFirstEdge v (paths j)) η := by
    cases paths j with
    | nil => simp [ordinarySpatialFirstEdge]
    | cons i p =>
      by_cases hi : i < k
      · simpa only [ordinarySpatialFirstEdge,dite_eq_left hi] using
          (hMom ⟨i,hi⟩).const_mul (a j)
      · simp [ordinarySpatialFirstEdge,hi]
  unfold pathFirstEdges
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp only [integral_const_mul,h,mul_zero,Finset.sum_const_zero]

/-- The genuine plane preorder addresses prescribed by a full shape. -/
def rankPaths (φ : OrdinarySpatialCylinder) : List (List ℕ) :=
  match φ with
  | .node (k := k) _ _ children =>
    [] :: (List.ofFn fun i : Fin k => (children i).rankPaths.map (List.cons i.val)).flatten

private def rankPreorderChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

private theorem ordinaryRankLabel_cons_eq (t : OrdinaryExplorationTree)
    (i : Fin (ordinaryRootBlackOrder (ordinaryRootReadout t.val.val).1).length)
    (p : List ℕ) :
    let r := ordinaryRootReadout t.val.val
    let j := ordinaryRootBlackOrderEquiv r.1 i
    ordinarySpatialRankLabel (i.val :: p) t.val.val =
      actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j) +
        ordinarySpatialRankLabel p (rankPreorderChild t j).val.val := by
  intro r j
  rw [ordinarySpatialRankLabel]
  simp only [dite_eq_left i.isLt]
  have h := ordinaryAngularOutgoingLabel_eq_originalChild r i
  change ordinaryRootDisplacementVector _ r i = _ at h
  rw [h]
  have hChild : ordinaryOrderedFiniteChildren (ordinaryRootBlackOrder r.1).length r i =
      (rankPreorderChild t j).val.val := by
    change ordinaryOrderedFiniteChildren (ordinaryRootBlackOrder r.1).length r i = r.2.2 j
    unfold ordinaryOrderedFiniteChildren
    exact dite_eq_left rfl
  change actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j) +
    ordinarySpatialRankLabel p
      (ordinaryOrderedFiniteChildren (ordinaryRootBlackOrder r.1).length r i) = _
  rw [hChild]

/-- On every original finite tree with the specified complete black
word, the true signed preorder labels are the true rank-path sums. -/
theorem labels_eq_rankPaths (φ : OrdinarySpatialCylinder) (t : OrdinaryExplorationTree)
    (hWord : ordinaryDegreeWordReadout t.val.val = φ.word) (d : ℕ) (L : ℝ) :
    (ordinarySpatialPreorder t d L).map OrdinarySpatialVisit.label =
      φ.rankPaths.map (fun p => L + ordinarySpatialRankLabel p t.val.val) := by
  induction φ generalizing t d L with
  | @node k f hf children ih =>
    let r := ordinaryRootReadout t.val.val
    let slots := ordinaryRootBlackOrder r.1
    let Δ (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
      actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j)
    obtain ⟨hk,hWords⟩ := (actualOrdinaryDegreeWord_childShape t k
      (fun i => (children i).word) (fun i => (children i).word_reads)).mp hWord
    have hK : slots.length = k := hk
    let e (i : Fin k) := ordinaryRootBlackOrderEquiv r.1 (Fin.cast hK.symm i)
    have hSlots : List.ofFn e = slots := by
      have hGet : (fun i : Fin k => slots[(Fin.cast hK.symm i).val]) = e := by
        funext i
        exact (ordinaryRootBlackOrderEquiv_apply r.1 _).symm
      rw [← hGet]
      apply List.ext_getElem
      · simp only [List.length_ofFn,hK]
      · intro n hn hns
        simp only [List.getElem_ofFn,Fin.val_cast]
    have hW : ordinarySpatialPreorder t d L = ⟨slots.length,d,L⟩ ::
        slots.flatMap (fun j => ordinarySpatialPreorder (rankPreorderChild t j) (d+1)
          (L + Δ j)) := by
      rw [ordinarySpatialPreorder]
      rfl
    have hChild (i : Fin k) :
        ordinaryDegreeWordReadout (rankPreorderChild t (e i)).val.val = (children i).word := by
      have hEq : ordinaryOrderedFiniteChildren k r i = (rankPreorderChild t (e i)).val.val := by
        unfold ordinaryOrderedFiniteChildren
        exact dite_eq_left hK
      rw [← hEq]
      exact hWords i
    rw [hW,rankPaths]
    simp only [List.map_cons,ordinarySpatialRankLabel,add_zero,List.map_flatMap]
    congr 1
    rw [← hSlots,List.flatMap_def,List.map_ofFn,List.map_flatten]
    apply congrArg List.flatten
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change (ordinarySpatialPreorder (rankPreorderChild t (e i)) (d+1) (L+Δ (e i))).map
      OrdinarySpatialVisit.label =
      ((children i).rankPaths.map (List.cons i.val)).map (fun p =>
        L + ordinarySpatialRankLabel p t.val.val)
    rw [ih i _ (hChild i) (d+1) (L+Δ (e i)),List.map_map]
    apply List.map_congr_left
    intro p _
    have h := ordinaryRankLabel_cons_eq t (Fin.cast hK.symm i) p
    change ordinarySpatialRankLabel (i.val :: p) t.val.val =
      Δ (e i) + ordinarySpatialRankLabel p (rankPreorderChild t (e i)).val.val at h
    simp only [Function.comp_apply,h,add_assoc]

/-- The measurable label coordinate at an actual preorder index reads
the true rank address prescribed by its fixed complete shape. -/
theorem coordinate_label_eq_rankPath (φ : OrdinarySpatialCylinder)
    (t : OrdinaryExplorationTree) (hWord : ordinaryDegreeWordReadout t.val.val = φ.word)
    (i : ℕ) :
    (ordinarySpatialCoordinates t.val.val).2.2 i =
      ordinarySpatialRankLabel ((φ.rankPaths[i]?).getD []) t.val.val := by
  rw [ordinarySpatialCoordinates_eq_preorder]
  change (((ordinarySpatialPreorder t 0 0)[i]?).map OrdinarySpatialVisit.label).getD 0 = _
  rw [← List.getElem?_map,φ.labels_eq_rankPaths t hWord 0 0,List.getElem?_map]
  cases h : φ.rankPaths[i]? <;> simp [ordinarySpatialRankLabel]

end OrdinarySpatialCylinder

end WP.V5.Brownian.BC.OrdinaryOffspring
