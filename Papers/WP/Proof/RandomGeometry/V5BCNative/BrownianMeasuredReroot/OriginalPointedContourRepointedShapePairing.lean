import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalHeightReturnPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeightReturns
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedHeightReturns

/-! The true red opposite visits are reproduced by reading the encoded
ordered shape using the original depth-first traversal. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm PublishedQuadrangulation DyckStep

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "DD" => RepointedDescendingDart c r
local notation "Shape" => c.repointedPlaneShape p r m hN hV root hRoot
local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot
local notation "Opp" => c.repointedContourOpposite p r m hN hV root hRoot
local notation "Flip" => c.repointedDiagonalFlip p r
local notation "Depth" => c.repointedContourDepth p r root

/-- The original shape's contour ranks and the actual red contour
have the same number of visits. -/
def repointedPlaneShape_visitIndex (start : DD) :
    Fin n ≃ Fin (planeContour (Shape start).val.toTree).length :=
  finCongr (hN.trans ((planeContour_dyck_duration (Shape start).val).trans
    (congrArg (2 * ·) (Shape start).property)).symm)

/-- Reading the recovered ordered shape with the original plane
traversal preserves the literal pairing of original red darts. -/
theorem repointedContourOpposite_eq_shape (start : DD) :
    let E := c.repointedPlaneShape_visitIndex p r m hN hV root hRoot start
    let w := (Shape start).val
    Opp start = E.trans ((planeContourOppositePerm w.toTree).trans E.symm) := by
  let w := (Shape start).val
  let f := w.toTree
  let E := c.repointedPlaneShape_visitIndex p r m hN hV root hRoot start
  let old := planeContourOppositePerm f
  let q := E.trans (old.trans E.symm)
  have hWord : DyckWord.ofTree f = w := DyckWord.ofTree_toTree w
  have hHeight (k : ℕ) (hk : k ≤ n) :
      planeDyckPrefixHeight (DyckWord.ofTree f) k = Depth start k := by
    rw [hWord]
    apply Int.ofNat.inj
    change (((w.toList.take k).count U - (w.toList.take k).count D : ℕ) : ℤ) = _
    rw [Nat.cast_sub (w.count_D_le_count_U k)]
    exact c.repointedPlaneShape_prefix_height p r m hN hV root hRoot start k hk
  have hInv : Function.Involutive (Opp start) := by
    intro i
    change (Index start).symm (Flip ((Index start) ((Index start).symm (Flip ((Index start) i))))) = i
    have hFlip : Flip (Flip ((Index start) i)) = (Index start) i := (Flip).left_inv _
    rw [Equiv.apply_symm_apply,hFlip,Equiv.symm_apply_apply]
  have hNe (i : Fin n) : Opp start i ≠ i := by
    intro h
    have he := congrArg (Index start) h
    change (Index start) ((Index start).symm (Flip ((Index start) i))) = (Index start) i at he
    rw [Equiv.apply_symm_apply] at he
    exact (c.repointedDiagonalFlip_spec p r ((Index start) i)).1 he
  have hInv' : Function.Involutive q := by
    intro i
    change E.symm (old (E (E.symm (old (E i))))) = i
    rw [Equiv.apply_symm_apply,show old (old (E i)) = E i from planeContourOppositePerm_involutive f (E i),
      Equiv.symm_apply_apply]
  have hNe' (i : Fin n) : q i ≠ i := by
    intro h
    have he := congrArg E h
    change E (E.symm (old (E i))) = E i at he
    rw [Equiv.apply_symm_apply] at he
    exact planeContourOppositePerm_ne_self f (E i) he
  apply oppositePairing_eq_of_firstHeightReturn (Depth start) (Opp start) q hInv hInv' hNe hNe'
  · exact c.repointedContour_opposite_first_height_return p r m hN hV root hRoot start
  · intro i hi
    let j := old (E i)
    have hJ : j.val = (q i).val := rfl
    have hI : (E i).val = i.val := rfl
    have hLess : E i < j := by change (E i).val < j.val; rwa [hI,hJ]
    have hJbound : (q i).val < n := (q i).isLt
    have h := planeContour_opposite_first_height_return f (E i) j hLess
      (planeContourOppositePerm_get f (E i))
    rw [hI,hJ] at h
    refine ⟨?_,?_⟩
    · simpa only [hHeight _ (Nat.succ_le_of_lt hJbound),hHeight _ i.isLt.le] using h.1
    · intro k hik hkj
      simpa only [hHeight _ i.isLt.le,hHeight _ (hkj.trans hJbound.le)] using h.2 k hik hkj

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
