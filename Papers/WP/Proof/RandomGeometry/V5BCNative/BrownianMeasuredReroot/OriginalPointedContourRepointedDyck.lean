import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedContourCycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformPlaneLabelledTrees

/-! The exact reconstructed contour closes after the original number
of darts. The graph depths along it give a Dyck code of the recovered
ordered plane tree rooted at any specified red corner. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open DyckStep SimpleGraph Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)

local notation "DD" => RepointedDescendingDart c r
local notation "F" => c.repointedContourCycle p r
local notation "Flip" => c.repointedDiagonalFlip p r
local notation "vertex" => repointedOldVertex c r

include hN hV in
private theorem repointedContourCycle_ne_self (root : RepointedDescendingDart c r)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (d : DD) : F d ≠ d := by
  intro he
  have hCycle : SameCycle (F) d (Flip d) :=
    c.repointedContourCycle_single_orbit p r m hN hV root hRoot d (Flip d)
  exact (c.repointedDiagonalFlip_spec p r d).1 (hCycle.eq_of_left he).symm

include hN hV in
/-- The true period is the number of original contour visits. -/
theorem repointedContourCycle_orderOf (root : RepointedDescendingDart c r)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (d : DD) : orderOf (F) = n := by
  classical
  let := Fintype.ofFinite DD
  have hNe (e : DD) : F e ≠ e := repointedContourCycle_ne_self c p r m hN hV root hRoot e
  have hF : (F).IsCycle := ⟨d,hNe d,
    fun e _ => c.repointedContourCycle_single_orbit p r m hN hV root hRoot d e⟩
  have hSupport : (F).support = Finset.univ := by
    ext e
    exact ⟨fun _ => Finset.mem_univ _,fun _ => Equiv.Perm.mem_support.mpr (hNe e)⟩
  rw [hF.orderOf,hSupport,Finset.card_univ,←Nat.card_eq_fintype_card,
    Nat.card_congr (c.repointedDescendingDartEquivRank r)]
  simp

variable (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "H" => c.repointedDiagonalGraph p r root

/-- Depth in the actual recovered red tree at the visited corner. -/
def repointedContourDepth (start : DD) (k : ℕ) : ℕ :=
  (H).dist (vertex start) (vertex (((F)^k) start))

include hN hV hRoot in
private theorem repointedContourDepth_step (start : DD) (k : ℕ) :
    repointedContourDepth c p r root start k = repointedContourDepth c p r root start (k+1) + 1 ∨
      repointedContourDepth c p r root start (k+1) = repointedContourDepth c p r root start k + 1 := by
  let d := ((F)^k) start
  have hT := c.repointedDiagonalGraph_isTree p r root hRoot m hN hV
  have hAdj : (H).Adj (vertex d) (vertex (Flip d)) :=
    c.repointedDiagonal_mem_edgeSet p r root hRoot m hN hV d
  have h := hT.dist_eq_dist_add_one_of_adj (vertex start) hAdj
  unfold repointedContourDepth
  rw [pow_succ',Equiv.Perm.mul_apply,c.repointedContourCycle_endpoint p r m hN hV]
  exact h

/-- The height step in the recovered contour. Its starting point is
the chosen actual rooted red corner. -/
def repointedContourDyckStep (start : DD) (k : ℕ) : DyckStep :=
  if repointedContourDepth c p r root start k < repointedContourDepth c p r root start (k+1)
    then U else D

private def contourInitialSteps (start : DD) (len : ℕ) : List DyckStep :=
  (List.range len).map (repointedContourDyckStep c p r root start)

private theorem contourInitialSteps_take (start : DD) (i len : ℕ) :
    (contourInitialSteps c p r root start len).take i =
      contourInitialSteps c p r root start (min i len) := by
  unfold contourInitialSteps
  rw [←List.map_take,List.take_range]

include hN hV hRoot in
private theorem contourInitialSteps_height (start : DD) (len : ℕ) :
    ((contourInitialSteps c p r root start len).count U : ℤ) -
        (contourInitialSteps c p r root start len).count D =
      repointedContourDepth c p r root start len := by
  induction len with
  | zero => simp [contourInitialSteps,repointedContourDepth]
  | succ k ih =>
    rw [contourInitialSteps,List.range_succ,List.map_append,List.count_append,List.count_append,
      Nat.cast_add,Nat.cast_add]
    change ((contourInitialSteps c p r root start k).count U : ℤ) +
      ([repointedContourDyckStep c p r root start k].count U : ℤ) -
        ((contourInitialSteps c p r root start k).count D +
          [repointedContourDyckStep c p r root start k].count D : ℤ) = _
    have h := repointedContourDepth_step c p r m hN hV root hRoot start k
    rcases h with hDown | hUp
    · have hNe : ¬ repointedContourDepth c p r root start k <
          repointedContourDepth c p r root start (k+1) := by omega
      simp [repointedContourDyckStep,hNe]
      omega
    · have hLt : repointedContourDepth c p r root start k <
          repointedContourDepth c p r root start (k+1) := by omega
      simp [repointedContourDyckStep,hLt]
      omega

/-- The actual red traversal gives an unrestricted rooted plane-tree
shape with the original number of edges. -/
def repointedPlaneShape (start : DD) :
    WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.PlaneShape m := by
  let l := contourInitialSteps c p r root start n
  have hPeriod := repointedContourCycle_orderOf c p r m hN hV root hRoot start
  have hPower : (F)^n = 1 :=
    (congrArg (fun k : ℕ => (F)^k) hPeriod.symm).trans (pow_orderOf_eq_one (F))
  have hLast : repointedContourDepth c p r root start n = 0 := by
    rw [repointedContourDepth,hPower,Equiv.Perm.one_apply,dist_self]
  let w : DyckWord := ⟨l,by
      have h := contourInitialSteps_height c p r m hN hV root hRoot start n
      change ((l.count U : ℤ) - l.count D) = _ at h
      omega,by
      intro i
      have he : l.take i = contourInitialSteps c p r root start (min i n) := by
        exact contourInitialSteps_take c p r root start i n
      rw [he]
      have h := contourInitialSteps_height c p r m hN hV root hRoot start (min i n)
      omega⟩
  refine ⟨w,?_⟩
  have hLen : w.toList.length = n := by simp [w,l,contourInitialSteps]
  have hSem := w.two_mul_semilength_eq_length
  omega

/-- The encoded word retains every original height of the real
recovered red traversal. -/
theorem repointedPlaneShape_prefix_height (start : DD) (k : ℕ) (hk : k ≤ n) :
    let w := (c.repointedPlaneShape p r m hN hV root hRoot start).val
    ((w.toList.take k).count U : ℤ) - (w.toList.take k).count D =
      c.repointedContourDepth p r root start k := by
  let w := (c.repointedPlaneShape p r m hN hV root hRoot start).val
  have hWord : w.toList = contourInitialSteps c p r root start n := rfl
  have he : w.toList.take k = contourInitialSteps c p r root start k := by
    rw [hWord,contourInitialSteps_take,Nat.min_eq_left hk]
  change ((w.toList.take k).count U : ℤ) - (w.toList.take k).count D = _
  rw [he]
  exact contourInitialSteps_height c p r m hN hV root hRoot start k

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
