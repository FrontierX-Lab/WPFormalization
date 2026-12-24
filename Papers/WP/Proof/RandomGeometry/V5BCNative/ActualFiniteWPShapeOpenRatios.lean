import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCFiniteForestLogLambdaMeasure
import Papers.WP.Proof.Topology.Classical.PlanarInvarianceOfDomain

/-! The original strict finite angle cell gives an open domain in its
literal intrinsic log ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology
open WP.V5.Brownian.BC.Common

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem continuous_first_pair (l r : Shape) : Continuous (firstAngles l r) :=
  continuous_apply _

private theorem continuous_left_block (l r : Shape) : Continuous (leftCoordinates l r) :=
  continuous_pi fun _ => continuous_apply _

private theorem continuous_right_block (l r : Shape) : Continuous (rightCoordinates l r) :=
  continuous_pi fun _ => continuous_apply _

private theorem isOpen_positive_incoming_strict (s : Shape) :
    IsOpen {p : ℝ × Coordinates s | 0 < p.1 ∧ StrictAdmissible p.1 s p.2} := by
  induction s with
  | nil =>
    have hEq : {p : ℝ × Coordinates BinaryTree.nil |
        0 < p.1 ∧ StrictAdmissible p.1 BinaryTree.nil p.2} =
        {p : ℝ × Coordinates BinaryTree.nil | 0 < p.1} ∩
        {p : ℝ × Coordinates BinaryTree.nil | p.1 < Real.pi} := by
      ext p
      change (0 < p.1 ∧ 0 ≤ p.1 ∧ p.1 < Real.pi) ↔ (0 < p.1 ∧ p.1 < Real.pi)
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.le,h.2⟩⟩
    rw [hEq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
  | node a l r hl hr =>
    cases a
    let L (p : ℝ × Coordinates (.node () l r)) :=
      ((firstAngles l r p.2).1,leftCoordinates l r p.2)
    let R (p : ℝ × Coordinates (.node () l r)) :=
      ((firstAngles l r p.2).2,rightCoordinates l r p.2)
    have hL : Continuous L :=
      ((continuous_first_pair l r).comp continuous_snd).fst.prodMk
        ((continuous_left_block l r).comp continuous_snd)
    have hR : Continuous R :=
      ((continuous_first_pair l r).comp continuous_snd).snd.prodMk
        ((continuous_right_block l r).comp continuous_snd)
    have hSum : Continuous fun p : ℝ × Coordinates (.node () l r) => (L p).1 + (R p).1 :=
      hL.fst.add hR.fst
    have hEq : {p : ℝ × Coordinates (.node () l r) |
        0 < p.1 ∧ StrictAdmissible p.1 (.node () l r) p.2} =
        {p | 0 < p.1} ∩ ({p | p.1 < Real.pi} ∩ ({p | p.1 < (L p).1 + (R p).1} ∩
        ({p | (L p).1 + (R p).1 < Real.pi} ∩
          (L ⁻¹' {p | 0 < p.1 ∧ StrictAdmissible p.1 l p.2} ∩
            R ⁻¹' {p | 0 < p.1 ∧ StrictAdmissible p.1 r p.2})))) := by
      ext p
      constructor
      · rintro ⟨hp,hCode⟩
        rcases hCode with ⟨_,hπ,hA,hB,hS,hS',hLeft,hRight⟩
        exact ⟨hp,hπ,hS,hS',⟨hA,hLeft⟩,⟨hB,hRight⟩⟩
      · rintro ⟨hp,hπ,hS,hS',⟨hA,hLeft⟩,⟨hB,hRight⟩⟩
        exact ⟨hp,hp.le,hπ,hA,hB,hS,hS',hLeft,hRight⟩
    rw [hEq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst hSum).inter ((isOpen_lt hSum continuous_const).inter
          ((hl.preimage hL).inter (hr.preimage hR)))))

/-- Strict finite angle configurations of incoming type zero form one open set. -/
theorem isOpen_actual_finite_shape_strict (s : Shape) :
    IsOpen {x : Coordinates s | StrictAdmissible 0 s x} := by
  cases s with
  | nil =>
    have h : {x : Coordinates BinaryTree.nil | StrictAdmissible 0 BinaryTree.nil x} = univ :=
      eq_univ_iff_forall.mpr fun _ => ⟨le_rfl,Real.pi_pos⟩
    rw [h]
    exact isOpen_univ
  | node a l r =>
    cases a
    let L (x : Coordinates (.node () l r)) := ((firstAngles l r x).1,leftCoordinates l r x)
    let R (x : Coordinates (.node () l r)) := ((firstAngles l r x).2,rightCoordinates l r x)
    have hL : Continuous L := (continuous_first_pair l r).fst.prodMk (continuous_left_block l r)
    have hR : Continuous R := (continuous_first_pair l r).snd.prodMk (continuous_right_block l r)
    have hSum : Continuous fun x => (L x).1 + (R x).1 := hL.fst.add hR.fst
    have hEq : {x : Coordinates (.node () l r) | StrictAdmissible 0 (.node () l r) x} =
        {x | 0 < (L x).1 + (R x).1} ∩ ({x | (L x).1 + (R x).1 < Real.pi} ∩
          (L ⁻¹' {p | 0 < p.1 ∧ StrictAdmissible p.1 l p.2} ∩
            R ⁻¹' {p | 0 < p.1 ∧ StrictAdmissible p.1 r p.2})) := by
      ext x
      constructor
      · rintro ⟨_,_,hA,hB,hS,hS',hLeft,hRight⟩
        exact ⟨hS,hS',⟨hA,hLeft⟩,⟨hB,hRight⟩⟩
      · rintro ⟨hS,hS',⟨hA,hLeft⟩,⟨hB,hRight⟩⟩
        exact ⟨le_rfl,Real.pi_pos,hA,hB,hS,hS',hLeft,hRight⟩
    rw [hEq]
    exact (isOpen_lt continuous_const hSum).inter
      ((isOpen_lt hSum continuous_const).inter
        (((isOpen_positive_incoming_strict l).preimage hL).inter
          ((isOpen_positive_incoming_strict r).preimage hR)))

private theorem isOpen_cubic_angle_cell : IsOpen actualBCTwoLeafOpenCell :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

private theorem continuousOn_cubic_log_ratios :
    ContinuousOn bcAngleLogLambdaRatios actualBCTwoLeafOpenCell := by
  intro p hp
  exact (hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2).continuousAt
    |>.continuousWithinAt

private theorem isOpenMap_cubic_log_ratios :
    IsOpenMap (fun p : actualBCTwoLeafOpenCell => bcAngleLogLambdaRatios p.val) := by
  intro U hU
  let V := Subtype.val '' U
  have hV : IsOpen (V : Set (ℝ × ℝ)) :=
    isOpen_cubic_angle_cell.isOpenMap_subtype_val _ hU
  have hSub : V ⊆ actualBCTwoLeafOpenCell := by
    rintro _ ⟨p,_,rfl⟩
    exact p.property
  have hC : Continuous fun p : V => bcAngleLogLambdaRatios p.val :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_cubic_log_ratios.mono hSub)
  have hI : Function.Injective (fun p : V => bcAngleLogLambdaRatios p.val) := by
    intro p q hpq
    exact Subtype.ext (actual_bc_angle_log_ratios_injOn (hSub p.property) (hSub q.property) hpq)
  have hImg : (fun p : actualBCTwoLeafOpenCell => bcAngleLogLambdaRatios p.val) '' U =
      range (fun p : V => bcAngleLogLambdaRatios p.val) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q.val,⟨q,hq,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨q,⟨p,hp,rfl⟩⟩,rfl⟩
      exact ⟨p,hp,rfl⟩
  rw [hImg]
  exact WP.Topology.Classical.PlanarInvarianceOfDomain.planar_invariance_of_domain V hV _ hC hI

/-- The finite strict shape fills an open set of its actual log ratios. -/
theorem isOpen_actual_finite_shape_log_ratios (s : Shape) :
    IsOpen (bcFiniteForestLogLambdaRatios s '' {x | StrictAdmissible 0 s x}) := by
  let A := Fin s.numNodes → actualBCTwoLeafOpenCell
  let pre (p : A) : Coordinates s := fun i => (p i).val
  let V := pre ⁻¹' {x | StrictAdmissible 0 s x}
  let f (p : A) : Coordinates s := fun i => bcAngleLogLambdaRatios (p i).val
  have hV : IsOpen V := (isOpen_actual_finite_shape_strict s).preimage
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hf : IsOpenMap f := IsOpenMap.piMap (fun _ => isOpenMap_cubic_log_ratios) (by simp)
  have hEq : f '' V = bcFiniteForestLogLambdaRatios s '' {x | StrictAdmissible 0 s x} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨pre x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      let q : A := fun i => ⟨x i,actual_bc_strict_node_angles s 0 x hx i⟩
      exact ⟨q,hx,rfl⟩
  rw [←hEq]
  exact hf _ hV

end WP.V5.Brownian.BC.FiniteForestGeometry
