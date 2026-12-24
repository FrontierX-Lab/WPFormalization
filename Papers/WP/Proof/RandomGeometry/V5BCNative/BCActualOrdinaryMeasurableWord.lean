import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootJointLaw

/-! A measurable finite lexicographic readout on the original ordinary
tree space, using the original number of leaves to bound its depth. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

instance ordinaryDegreeWord_measurableSpace : MeasurableSpace (List ℕ) := ⊤

instance ordinaryDegreeWord_measurableSingleton : MeasurableSingletonClass (List ℕ) :=
  ⟨fun _ => trivial⟩

open Classical in
/-- Enumerate the actual retained black branches in their boundary order. -/
def ordinaryRootBlackOrder (p : OrdinaryRootTag) :
    List (OrdinaryRootBlackSlot p.1 p.2) :=
  ((List.finRange p.1.numLeaves).map (leafNodeOrder p.1).symm).filterMap
    fun i => if h : p.2 ≠ some i then some ⟨i, h⟩ else none

/-- Combine the given words on the actual complete black children, in
their retained boundary order, and prefix the actual child count. -/
def ordinaryForestWords (words : FiniteTree → List ℕ) (root : OrdinaryRootForest) : List ℕ :=
  let slots := ordinaryRootBlackOrder root.1
  slots.length :: slots.flatMap fun j => words (root.2.2 j)

/-- The original root readout produces the degree first and then runs
through every complete black child subtree in the retained boundary order. -/
def ordinaryBoundedDegreeWord : ℕ → FiniteTree → List ℕ
  | 0, _ => []
  | n + 1, tree => ordinaryForestWords (ordinaryBoundedDegreeWord n) (ordinaryRootReadout tree)

private theorem measurable_flatMap_degreeWords {A J : Type*} [MeasurableSpace A]
    (words : J → A → List ℕ) (hWords : ∀ j, Measurable (words j)) (order : List J) :
    Measurable (fun x => order.flatMap fun j => words j x) := by
  induction order with
  | nil => exact measurable_const
  | cons j js ih =>
    have hAppend : Measurable (fun w : List ℕ × List ℕ => w.1 ++ w.2) :=
      measurable_of_countable _
    change Measurable (fun x => words j x ++ js.flatMap fun k => words k x)
    exact hAppend.comp ((hWords j).prodMk ih)

theorem measurable_ordinaryForestWords {words : FiniteTree → List ℕ} (h : Measurable words) :
    Measurable (ordinaryForestWords words) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let J := OrdinaryRootBlackSlot p.1 p.2
  let X := Coordinates p.1 × (J → FiniteTree)
  let order := ordinaryRootBlackOrder p
  let childWords (j : J) (x : X) := words (x.2 j)
  have hWords (j : J) : Measurable (childWords j) :=
    h.comp ((measurable_pi_apply j).comp measurable_snd)
  have hCons : Measurable (fun w : List ℕ => order.length :: w) := measurable_of_countable _
  exact hCons.comp (measurable_flatMap_degreeWords childWords hWords order)

theorem measurable_ordinaryBoundedDegreeWord (n : ℕ) :
    Measurable (ordinaryBoundedDegreeWord n) := by
  induction n with
  | zero => exact measurable_const
  | succ _ ih => exact (measurable_ordinaryForestWords ih).comp measurable_ordinaryRootReadout

/-- Read a complete physical word with depth budget given by the actual
input shape. -/
def ordinaryDegreeWordReadout (tree : FiniteTree) : List ℕ :=
  ordinaryBoundedDegreeWord tree.1.numLeaves tree

theorem measurable_ordinaryDegreeWordReadout : Measurable ordinaryDegreeWordReadout :=
  WP.V5.BC.measurable_sigma_sections _ fun s =>
    (measurable_ordinaryBoundedDegreeWord s.numLeaves).comp (WP.V5.BC.measurable_sigma_inclusion s)

end WP.V5.Brownian.BC.OrdinaryOffspring
