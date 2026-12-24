import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatDefs

/-! Evaluation in natural numbers with fixed denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

def D : ℕ := 1574407843128594825211702031203503888365333089920985588800000

def sn (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sn f n + f n

def tab (F : (ℕ → ℕ) → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => fun j => if j = n then F (tab F n) n else tab F n j

def entry (F : (ℕ → ℕ) → ℕ → ℕ) (n : ℕ) : ℕ := tab F (n + 1) n

def kn (r n : ℕ) : ℕ := D ^ n * oddFactorial r / (n.factorial * oddFactorial (r + n))

def pPos (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (if n % 2 = 0 then kn 2 n else 0) +
    sn (fun i => if (n - i) % 2 = 0 then 0 else a i * kn 1 (n - i)) n

def pNeg (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  sn (fun i => if (n - i) % 2 = 0 then a i * kn 1 (n - i) else 0) n +
    (if n % 2 = 0 then 0 else kn 2 n)

def pn (n : ℕ) := entry (fun a j => pPos a j - pNeg a j) n

def tStep (x : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => D * x * sn (fun i => a i * pn (n - i)) (n + 1) / (4500 * (n + 1))

def tn (x n : ℕ) := entry (tStep x) n

def good (x n : ℕ) : Prop :=
  ∀ j : Fin n, 4500 * (j.val + 1) * tn x (j.val + 1) =
    D * x * sn (fun i => tn x i * pn (j.val - i)) (j.val + 1)

instance goodDec (x n : ℕ) : Decidable (good x n) := by
  unfold good
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
