import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatNat

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem sn_fin (f : ℕ → ℕ) (n : ℕ) : sn f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [sn]
  | succ n ih =>
    rw [sn, ih, Fin.sum_univ_castSucc]
    rfl

private theorem kcheck : ∀ r : Fin 3, ∀ n : Fin 65, 1 ≤ r.val →
    kn r.val n.val * (n.val.factorial * oddFactorial (r.val + n.val)) =
      D ^ n.val * oddFactorial r.val := by
  decide +kernel

theorem Hkn (r n : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : n ≤ 64) :
    kn r n * (n.factorial * oddFactorial (r + n)) = D ^ n * oddFactorial r :=
  kcheck ⟨r, by omega⟩ ⟨n, by omega⟩ hr

private theorem pcheck : ∀ n : Fin 65, pn n.val + pNeg pn n.val = pPos pn n.val := by
  decide +kernel

theorem Hpn (n : ℕ) (hn : n ≤ 64) :
    pn n + (∑ i : Fin n, if (n - i.val) % 2 = 0 then pn i.val * kn 1 (n - i.val) else 0) +
      (if n % 2 = 0 then 0 else kn 2 n) =
    (if n % 2 = 0 then kn 2 n else 0) +
      ∑ i : Fin n, if (n - i.val) % 2 = 0 then 0 else pn i.val * kn 1 (n - i.val) := by
  have h : pn n + pNeg pn n = pPos pn n := pcheck ⟨n, by omega⟩
  simpa only [pNeg, pPos, sn_fin, ← add_assoc] using h

theorem tn_zero (x : ℕ) : tn x 0 = 1 := by
  simp [tn, entry, tab, tStep]

theorem good.mono {x m n : ℕ} (h : good x n) (hm : m ≤ n) : good x m :=
  fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

theorem Htn (x n : ℕ) (h : good x (n + 1)) :
    4500 * (n + 1) * tn x (n + 1) = D * x * ∑ i : Fin (n + 1), tn x i.val * pn (n - i.val) := by
  simpa only [sn_fin] using h ⟨n, Nat.lt_succ_self _⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
