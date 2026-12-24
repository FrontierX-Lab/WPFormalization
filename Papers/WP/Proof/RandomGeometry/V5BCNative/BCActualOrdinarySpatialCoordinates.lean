import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialPhysicalLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryConditionalWord

/-! Measurable coordinates of the actual spatial tree on its original
finite angular sample space, and its original black-size restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CodeCoordinates
open WP.V5.Brownian.BC.Geometry

private abbrev OrdinaryPortPathWord := List (List (List Bool))

local instance : MeasurableSpace OrdinaryPortPathWord := ⊤
local instance : MeasurableSingletonClass OrdinaryPortPathWord := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨fun _ => trivial⟩

private def ordinaryBoundedPortPaths : ℕ → FiniteTree → OrdinaryPortPathWord
  | 0, _ => []
  | n+1, t =>
    let r := ordinaryRootReadout t
    [] :: (ordinaryRootBlackOrder r.1).flatMap (fun j =>
      (ordinaryBoundedPortPaths n (r.2.2 j)).map (List.cons (ordinaryRootBlackChildAddress r j)))

private theorem measurable_bounded_portPaths (n : ℕ) :
    Measurable (ordinaryBoundedPortPaths n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (r : OrdinaryRootForest) :=
      ([] : List (List Bool)) :: (ordinaryRootBlackOrder r.1).flatMap (fun j =>
        (ordinaryBoundedPortPaths n (r.2.2 j)).map (List.cons (ordinaryRootBlackChildAddress r j)))
    have hF : Measurable F := by
      classical
      apply WP.V5.BC.measurable_sigma_sections
      intro p
      let J := OrdinaryRootBlackSlot p.1 p.2
      let X := Coordinates p.1 × (J → FiniteTree)
      let W (j : J) (x : X) := (ordinaryBoundedPortPaths n (x.2 j)).map
        (List.cons (nodeAddress p.1 (embedLeafNode p.1 j.val)))
      have hW (j : J) : Measurable (W j) := by
        have hMap : Measurable (List.map (List.cons (nodeAddress p.1 (embedLeafNode p.1 j.val)))) :=
          measurable_of_countable _
        exact hMap.comp (ih.comp ((measurable_pi_apply j).comp measurable_snd))
      have hFlat (l : List J) : Measurable (fun x : X => l.flatMap fun j => W j x) := by
        induction l with
        | nil => exact measurable_const
        | cons j l ihL =>
          let A (z : OrdinaryPortPathWord × OrdinaryPortPathWord) := z.1 ++ z.2
          exact (measurable_of_countable A).comp ((hW j).prodMk ihL)
      exact (measurable_of_countable (List.cons ([] : List (List Bool)))).comp
        (hFlat (ordinaryRootBlackOrder p))
    exact hF.comp measurable_ordinaryRootReadout

private def ordinaryPortPathReadout (t : FiniteTree) : OrdinaryPortPathWord :=
  ordinaryBoundedPortPaths t.1.numLeaves t

private theorem measurable_ordinaryPortPathReadout : Measurable ordinaryPortPathReadout :=
  WP.V5.BC.measurable_sigma_sections _ fun s =>
    (measurable_bounded_portPaths s.numLeaves).comp (WP.V5.BC.measurable_sigma_inclusion s)

private theorem ordinaryBoundedPortPaths_eq (n : ℕ) (t : OrdinaryExplorationTree)
    (hSize : t.val.val.1.numLeaves ≤ n) :
    ordinaryBoundedPortPaths n t.val.val = actualOrdinaryPreorderPortPaths t := by
  induction n generalizing t with
  | zero =>
    have h := t.val.val.1.numLeaves_pos
    omega
  | succ n ih =>
    rw [ordinaryBoundedPortPaths,actualOrdinaryPreorderPortPaths]
    congr 1
    apply congrArg (List.flatMap · (ordinaryRootBlackOrder (ordinaryRootReadout t.val.val).1))
    funext j
    let r := ordinaryRootReadout t.val.val
    obtain ⟨hStrict,hRight,hLt⟩ := ordinaryRootReadout_child_strict_and_size t j
    let child : OrdinaryExplorationTree := ⟨⟨r.2.2 j,hStrict⟩,hRight⟩
    have hBound : child.val.val.1.numLeaves ≤ n :=
      Nat.le_of_lt_succ (hLt.trans_le hSize)
    rw [ih child hBound]
    rfl

/-- The actual ordered arity and depth words, together with the signed
physical labels of those vertices, extended by zero outside the word. -/
def ordinarySpatialCoordinates (t : FiniteTree) : List ℕ × List ℕ × (ℕ → ℝ) :=
  (ordinaryDegreeWordReadout t, (ordinaryPortPathReadout t).map List.length,
    fun i => ((trace (.inl t) (((ordinaryPortPathReadout t)[i]?).getD []).flatten).map
      Prod.snd).getD 0)

theorem measurable_ordinarySpatialCoordinates : Measurable ordinarySpatialCoordinates := by
  let A (q : FiniteTree × List Bool) := ((trace (.inl q.1) q.2).map Prod.snd).getD 0
  have hA : Measurable A := by
    intro S hS
    have hUnion : A ⁻¹' S = ⋃ p : List Bool,
        (fun q : FiniteTree × List Bool => A (q.1,p)) ⁻¹' S ∩ Prod.snd ⁻¹' {p} := by
      ext q
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
      constructor
      · intro h
        exact ⟨q.2,by simpa only [Prod.mk.eta] using h,rfl⟩
      · rintro ⟨p,hp,hEq⟩
        simpa only [← hEq,Prod.mk.eta] using hp
    rw [hUnion]
    exact MeasurableSet.iUnion fun p =>
      ((((measurable_trace_label p).comp measurable_inl).comp measurable_fst) hS).inter
        (measurable_snd (measurableSet_singleton p))
  have hD : Measurable (fun t => (ordinaryPortPathReadout t).map List.length) :=
    (measurable_of_countable (List.map (List.length : List (List Bool) → ℕ))).comp
      measurable_ordinaryPortPathReadout
  have hL (i : ℕ) :
        Measurable (fun t => A (t,(((ordinaryPortPathReadout t)[i]?).getD []).flatten)) :=
    hA.comp (measurable_id.prodMk ((measurable_of_countable
      (fun p : OrdinaryPortPathWord => (p[i]?.getD []).flatten)).comp
        measurable_ordinaryPortPathReadout))
  exact measurable_ordinaryDegreeWordReadout.prodMk (hD.prodMk (Measurable.of_eval hL))

/-- The measurable coordinates are literally the arities, depths and
signed labels of the native spatial preorder on the genuine finite trees. -/
theorem ordinarySpatialCoordinates_eq_preorder (t : OrdinaryExplorationTree) :
    let v := ordinarySpatialPreorder t 0 0
    ordinarySpatialCoordinates t.val.val =
      (v.map OrdinarySpatialVisit.arity,v.map OrdinarySpatialVisit.depth,
        fun i => ((v[i]?).map OrdinarySpatialVisit.label).getD 0) := by
  dsimp only [ordinarySpatialCoordinates]
  rw [show ordinaryPortPathReadout t.val.val = actualOrdinaryPreorderPortPaths t from
    ordinaryBoundedPortPaths_eq _ _ le_rfl]
  have hp := ordinarySpatialPreorder_projections t 0 0
  have hD := hp.2
  simp only [zero_add,List.map_id_fun',id_eq] at hD
  rw [hp.1, hD, actualOrdinaryPreorderPortPaths_map_length]
  congr 1
  congr 1
  funext i
  have hv := congrArg (fun l : List ℝ => l[i]?)
    (ordinarySpatialPreorder_labels_eq_physicalTrace t 0 0)
  simp only [List.getElem?_map,zero_add] at hv
  rw [hv]
  cases h : (actualOrdinaryPreorderPortPaths t)[i]? <;> rfl

/-- The original full spatial tree law conditioned on the actual number
of black vertices, before the conversion to physical-leaf conditioning. -/
def originalOrdinarySpatialBlackSizeLaw (n : ℕ) :
    Measure (List ℕ × List ℕ × (ℕ → ℝ)) :=
  let μ := criticalTreeMeasure (Real.pi / 2)
  let S := {t : FiniteTree | (ordinaryDegreeWordReadout t).length = n}
  ((μ S)⁻¹ • μ.restrict S).map ordinarySpatialCoordinates

/-- The unlabelled marginal of that full spatial law is the exact native
ordinary first-passage law at the same black-tree size. -/
theorem originalOrdinarySpatialBlackSizeLaw_map_arity {n : ℕ} [NeZero n] :
    (originalOrdinarySpatialBlackSizeLaw n).map Prod.fst =
      (let ν := Measure.pi fun _ : Fin n => actualBCOffspringIncrement
       (ν (firstPassageWord n))⁻¹ • ν.restrict (firstPassageWord n)).map
        ordinaryWordOfIncrements := by
  let S : Set (List ℕ) := {w | w.length = n}
  have hMeas : MeasurableSet S := (Set.to_countable _).measurableSet
  unfold originalOrdinarySpatialBlackSizeLaw
  rw [Measure.map_map measurable_fst measurable_ordinarySpatialCoordinates]
  change ((((criticalTreeMeasure (Real.pi / 2)) (ordinaryDegreeWordReadout ⁻¹' S))⁻¹) •
    (criticalTreeMeasure (Real.pi / 2)).restrict
      (ordinaryDegreeWordReadout ⁻¹' S)).map ordinaryDegreeWordReadout = _
  rw [Measure.map_smul _ measurable_ordinaryDegreeWordReadout.aemeasurable,
    ← Measure.restrict_map measurable_ordinaryDegreeWordReadout hMeas,
    ← Measure.map_apply measurable_ordinaryDegreeWordReadout hMeas]
  exact originalOrdinaryDegreeWordLaw_condition_length

private def alternatingArityWord : List ℕ → List ℕ
  | [] => []
  | k :: rest => k :: rest.flatMap (fun a => [1,a])

private def alternatingDepthWord : List ℕ → List ℕ
  | [] => []
  | d :: rest => (2 * d) :: rest.flatMap (fun a => [2 * a - 1,2 * a])

private def alternatingLabelWord : List ℝ → List ℝ
  | [] => []
  | x :: rest => x :: rest.flatMap (fun a => [a,a])

/-- The Borel coordinates of the actual alternating spatial tree. In
preorder, type one occurs at each odd index before its unique child. -/
def alternatingSpatialCoordinates (w : List ℕ × List ℕ × (ℕ → ℝ)) :
    List ℕ × List ℕ × (ℕ → ℝ) :=
  (alternatingArityWord w.1,alternatingDepthWord w.2.1,fun i => w.2.2 ((i + 1) / 2))

theorem measurable_alternatingSpatialCoordinates : Measurable alternatingSpatialCoordinates :=
  ((measurable_of_countable alternatingArityWord).comp measurable_fst).prodMk
    (((measurable_of_countable alternatingDepthWord).comp measurable_snd.fst).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply ((i+1)/2)).comp measurable_snd.snd))

private theorem alternatingSpatialPreorder_arity_word (v : List OrdinarySpatialVisit) :
    (alternatingSpatialPreorder v).map AlternatingSpatialVisit.arity =
      alternatingArityWord (v.map OrdinarySpatialVisit.arity) := by
  cases v with
  | nil => rfl
  | cons x xs =>
    simp only [alternatingSpatialPreorder, alternatingArityWord, List.map_nil,List.map_cons,
      List.map_flatMap,List.flatMap_map]
    rfl

private theorem alternatingSpatialPreorder_depth_word (v : List OrdinarySpatialVisit) :
    (alternatingSpatialPreorder v).map AlternatingSpatialVisit.depth =
      alternatingDepthWord (v.map OrdinarySpatialVisit.depth) := by
  cases v with
  | nil => rfl
  | cons x xs =>
    simp only [alternatingSpatialPreorder, alternatingDepthWord, List.map_nil,List.map_cons,
      List.map_flatMap,List.flatMap_map]
    rfl

private theorem alternatingSpatialPreorder_label_word (v : List OrdinarySpatialVisit) :
    (alternatingSpatialPreorder v).map AlternatingSpatialVisit.label =
      alternatingLabelWord (v.map OrdinarySpatialVisit.label) := by
  cases v with
  | nil => rfl
  | cons x xs =>
    simp only [alternatingSpatialPreorder, alternatingLabelWord, List.map_nil,List.map_cons,
      List.map_flatMap,List.flatMap_map]
    rfl

private theorem labelPairs_getElem? (z : List ℝ) (i : ℕ) :
    (z.flatMap fun u => [u,u])[i]? = z[i / 2]? := by
  induction z generalizing i with
  | nil => simp
  | cons x zs ih =>
    rcases i with _ | _ | j
    · rfl
    · rfl
    · have hi : (j + 1 + 1) / 2 = j / 2 + 1 := by omega
      change (zs.flatMap fun u => [u,u])[j]? = (x :: zs)[(j + 1 + 1) / 2]?
      rw [hi]
      exact ih j

private theorem alternatingLabelWord_getElem? (z : List ℝ) (i : ℕ) :
    (alternatingLabelWord z)[i]? = z[(i + 1) / 2]? := by
  cases z with
  | nil => simp [alternatingLabelWord]
  | cons x xs =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : (i.succ + 1) / 2 = i / 2 + 1 := by omega
      rw [hi]
      exact labelPairs_getElem? xs i

/-- The Borel alternating coordinates agree on all genuine finite input
trees with the true unary-inserted spatial preorder and its labels. -/
theorem alternatingSpatialCoordinates_eq_preorder (t : OrdinaryExplorationTree) :
    let v := ordinaryTwoTypeSpatialPreorder t 0
    alternatingSpatialCoordinates (ordinarySpatialCoordinates t.val.val) =
      (v.map AlternatingSpatialVisit.arity,v.map AlternatingSpatialVisit.depth,
        fun i => ((v[i]?).map AlternatingSpatialVisit.label).getD 0) := by
  unfold ordinaryTwoTypeSpatialPreorder
  rw [ordinarySpatialCoordinates_eq_preorder]
  dsimp only [alternatingSpatialCoordinates]
  rw [alternatingSpatialPreorder_arity_word,alternatingSpatialPreorder_depth_word]
  congr 1
  congr 1
  funext i
  have hWord := congrArg (fun w : List ℝ => w[i]?)
    (alternatingSpatialPreorder_label_word (ordinarySpatialPreorder t 0 0))
  rw [alternatingLabelWord_getElem?, List.getElem?_map, List.getElem?_map] at hWord
  rw [hWord]

/-- The true two-type spatial law, conditioned by the original size of the
type-zero generation word, with the inserted type-one vertices retained. -/
def actualAlternatingSpatialBlackSizeLaw (n : ℕ) :
    Measure (List ℕ × List ℕ × (ℕ → ℝ)) :=
  (originalOrdinarySpatialBlackSizeLaw n).map alternatingSpatialCoordinates

/-- Forgetting spatial marks from the actual two-type finite law inserts
the unary type in the exact first-passage word of the original black law. -/
theorem actualAlternatingSpatialBlackSizeLaw_map_arity {n : ℕ} [NeZero n] :
    (actualAlternatingSpatialBlackSizeLaw n).map Prod.fst =
      (let ν := Measure.pi fun _ : Fin n => actualBCOffspringIncrement
       (ν (firstPassageWord n))⁻¹ • ν.restrict (firstPassageWord n)).map
        (alternatingArityWord ∘ ordinaryWordOfIncrements) := by
  unfold actualAlternatingSpatialBlackSizeLaw
  have hAr : Measurable alternatingArityWord := measurable_of_countable _
  rw [Measure.map_map measurable_fst measurable_alternatingSpatialCoordinates]
  change (originalOrdinarySpatialBlackSizeLaw n).map (alternatingArityWord ∘ Prod.fst) = _
  rw [← Measure.map_map hAr measurable_fst,originalOrdinarySpatialBlackSizeLaw_map_arity,
    Measure.map_map hAr (measurable_of_countable _)]

end WP.V5.Brownian.BC.OrdinaryOffspring
