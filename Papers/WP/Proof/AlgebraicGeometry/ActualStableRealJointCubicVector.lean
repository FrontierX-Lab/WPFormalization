import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicRows

/-! Exact integer vectors for linear combinations of eleven top-degree pairings. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External.TopPairing (insertionCoeff)

structure Coeff where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  a9 : ℤ
  a10 : ℤ

def emptyCoeff : Coeff := ⟨0,0,0,0,0,0,0,0,0,0,0⟩

def extend (k : ℤ) (x y : Coeff) : Coeff :=
  ⟨k * x.a0 + y.a0,
   k * x.a1 + y.a1,
   k * x.a2 + y.a2,
   k * x.a3 + y.a3,
   k * x.a4 + y.a4,
   k * x.a5 + y.a5,
   k * x.a6 + y.a6,
   k * x.a7 + y.a7,
   k * x.a8 + y.a8,
   k * x.a9 + y.a9,
   k * x.a10 + y.a10⟩

variable (P : PsiTheory)

def evaluate (x : Coeff) : ℝ :=
  x.a0 * mixedGap P 3 [2,2,2,2,2,2] 0 +
  x.a1 * mixedGap P 3 [2,2,2,2,3] 0 +
  x.a2 * mixedGap P 3 [2,2,2,4] 0 +
  x.a3 * mixedGap P 3 [2,2,3,3] 0 +
  x.a4 * mixedGap P 3 [2,2,5] 0 +
  x.a5 * mixedGap P 3 [2,3,4] 0 +
  x.a6 * mixedGap P 3 [2,6] 0 +
  x.a7 * mixedGap P 3 [3,3,3] 0 +
  x.a8 * mixedGap P 3 [3,5] 0 +
  x.a9 * mixedGap P 3 [4,4] 0 +
  x.a10 * mixedGap P 3 [7] 0

theorem extend_eval (k : ℤ) (x y : Coeff) :
    evaluate P (extend k x y) = (k : ℝ) * evaluate P x + evaluate P y := by
  simp only [evaluate,extend,Int.cast_add,Int.cast_mul]
  ring

def Row (d : List ℕ) (m : ℕ) (x : Coeff) : Prop :=
  scaled P d m = evaluate P x

def Represents (L : List Term) (x : Coeff) : Prop :=
  readTerms P L = evaluate P x

theorem done_row : Represents P [] emptyCoeff := by
  simp [Represents,readTerms,emptyCoeff,evaluate]

variable {P}

theorem prepend_row (k : ℤ) (d : List ℕ) (m : ℕ) {x y : Coeff} {L : List Term}
    (h : Row P (d.insertionSort (· ≤ ·)) m x) (t : Represents P L y) :
    Represents P ((k,d,m) :: L) (extend k x y) := by
  change (k : ℝ) * scaled P d m + readTerms P L = _
  rw [extend_eval, ← show scaled P (d.insertionSort (· ≤ ·)) m = evaluate P x from h,
    ← show readTerms P L = evaluate P y from t, scaled, scaled,
    mixed_perm P 3 (List.perm_insertionSort (· ≤ ·) d)]

theorem assemble {d : List ℕ} {m : ℕ} {x : Coeff} {L : List Term}
    (e : scaled P d m = readTerms P L) (h : Represents P L x) :
    Row P (d.insertionSort (· ≤ ·)) m x := by
  unfold Row
  rw [scaled,mixed_perm P 3 (List.perm_insertionSort (· ≤ ·) d)]
  exact e.trans h

variable (P)

theorem top0 : Row P [2,2,2,2,2,2] 0 ⟨1,0,0,0,0,0,0,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top1 : Row P [2,2,2,2,3] 0 ⟨0,1,0,0,0,0,0,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top2 : Row P [2,2,2,4] 0 ⟨0,0,1,0,0,0,0,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top3 : Row P [2,2,3,3] 0 ⟨0,0,0,1,0,0,0,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top4 : Row P [2,2,5] 0 ⟨0,0,0,0,1,0,0,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top5 : Row P [2,3,4] 0 ⟨0,0,0,0,0,1,0,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top6 : Row P [2,6] 0 ⟨0,0,0,0,0,0,1,0,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top7 : Row P [3,3,3] 0 ⟨0,0,0,0,0,0,0,1,0,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top8 : Row P [3,5] 0 ⟨0,0,0,0,0,0,0,0,1,0,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top9 : Row P [4,4] 0 ⟨0,0,0,0,0,0,0,0,0,1,0⟩ := by
  simp [Row,scaled,evaluate]

theorem top10 : Row P [7] 0 ⟨0,0,0,0,0,0,0,0,0,0,1⟩ := by
  simp [Row,scaled,evaluate]

theorem at_cusp {n : ℕ} (hn : 0 < n) {x : Coeff}
    (h : Row P (List.replicate n 0) (6 + n) x) : evaluate P x = 0 := by
  have hc := (mixed_iff P 3 (List.replicate n 0)).mpr
    (Cutting.actual_cusp_kappa P hn (by unfold Stable; omega))
  have he : deficit 3 (List.replicate n 0) = 6 + n := by
    simp [deficit,dimension]
    omega
  rw [he] at hc
  rw [← show scaled P (List.replicate n 0) (6 + n) = evaluate P x from h,scaled,hc,mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
