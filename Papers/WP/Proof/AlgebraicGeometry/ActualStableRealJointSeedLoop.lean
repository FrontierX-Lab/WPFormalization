import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedOne

/-! Explicit genus-one contributions of the normalization of a self-node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


theorem elliptic_unit (d e : List ℤ) (h : 0 < d.length) :
    geometricPsi 1 (d ++ 1 :: e) = ((d.length + e.length : ℕ) : ℝ) *
      geometricPsi 1 (d ++ e) := by
  have hs : WP.Stable 1 (d ++ e).length := by
    unfold WP.Stable
    rw [List.length_append]
    omega
  rw [geometricPsi_dilaton_at _ List.perm_middle hs, List.length_append]
  norm_num

def ellipticPair (k : ℕ) :=
  geometricPsi 1 (List.replicate k 0 ++ [(k:ℤ),2])

theorem pair_step (k : ℕ) :
    ellipticPair (k+1) = ellipticPair k + ((k:ℝ)+1)/24 := by
  have he := elliptic_unit (List.replicate k 0 ++ [(k:ℤ)+1]) [] (by simp)
  rw [List.append_nil, List.append_assoc] at he
  rw [ellipticPair, string_auxiliary _ _ _ (by decide) (by simp), ellipticPair]
  norm_num [Finset.sum_range_succ] at he ⊢
  rw [he, elliptic_one]
  ring

theorem pair_value (k : ℕ) :
    ellipticPair k = ((k:ℝ) * (k+1) + 2) / 48 := by
  induction k with
  | zero =>
    have he := elliptic_one 1
    norm_num [ellipticPair] at he ⊢
    exact he
  | succ k ih =>
    rw [pair_step, ih, Nat.cast_succ]
    ring

def ellipticTriple (k : ℕ) :=
  geometricPsi 1 (List.replicate (k+1) 0 ++ [(k:ℤ),2,2])

theorem triple_step (k : ℕ) :
    ellipticTriple (k+1) = ellipticTriple k + 2 * ((k:ℝ)+3) * ellipticPair (k+1) := by
  have ha := elliptic_unit (List.replicate (k+1) 0 ++ [(k:ℤ)+1]) [2] (by simp)
  have hb := elliptic_unit (List.replicate (k+1) 0 ++ [(k:ℤ)+1,2]) [] (by simp)
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at ha hb
  rw [ellipticTriple, string_auxiliary _ _ _ (by decide) (by simp), ellipticTriple,
    ellipticPair]
  norm_num [Finset.sum_range_succ] at ha hb ⊢
  rw [ha, hb]
  ring

theorem loop_pair : Loop.unordered 2 [4,2] = 11/48 := by
  rw [Loop.unordered_eq 2 _ (by norm_num)]
  change ellipticPair 4 / 2 = _
  rw [pair_value]
  norm_num

theorem loop_triple : Loop.unordered 2 [3,2,2] = 59/24 := by
  rw [Loop.unordered_eq 2 _ (by norm_num)]
  change ellipticTriple 3 / 2 = _
  have h : ellipticTriple 0 = ellipticPair 2 := rfl
  rw [triple_step 2, triple_step 1, triple_step 0, h]
  norm_num [pair_value]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant
