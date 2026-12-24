import Mathlib

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Matrix Finset

/-- Each cyclic slot supplies one oriented difference. In length two these are two edges. -/
def cycleIncidence (m : ℕ) [NeZero m] : Matrix (ZMod m) (ZMod m) ℝ :=
  fun i j => (if j=i+1 then 1 else 0)-(if j=i then 1 else 0)

/-- The actual weighted cycle Laplacian D-transpose D, including parallel rows at m=2. -/
def cycleLaplacian (m : ℕ) [NeZero m] : Matrix (ZMod m) (ZMod m) ℝ :=
  (cycleIncidence m)ᵀ*cycleIncidence m

lemma cycleIncidence_mulVec (m : ℕ) [NeZero m] (f : ZMod m→ℝ) (i : ZMod m) :
    (cycleIncidence m*ᵥf) i=f (i+1)-f i := by
  classical
  simp [cycleIncidence,mulVec,dotProduct,sub_mul,sum_sub_distrib]

lemma cycleIncidence_transpose_mulVec (m : ℕ) [NeZero m] (f : ZMod m→ℝ) (i : ZMod m) :
    ((cycleIncidence m)ᵀ*ᵥf) i=f (i-1)-f i := by
  classical
  have he (j : ZMod m) : i=j+1 ↔ j=i-1 := by
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      rw [h]
      ring
  simp only [mulVec,dotProduct,transpose_apply,cycleIncidence,he,sub_mul,ite_mul,one_mul,zero_mul,
    sum_sub_distrib]
  simp

lemma cycleLaplacian_mulVec (m : ℕ) [NeZero m] (f : ZMod m→ℝ) (i : ZMod m) :
    (cycleLaplacian m*ᵥf) i=2*f i-f (i-1)-f (i+1) := by
  rw [cycleLaplacian,←mulVec_mulVec,cycleIncidence_transpose_mulVec]
  simp only [cycleIncidence_mulVec,sub_add_cancel]
  ring

lemma cycleLaplacian_posSemidef (m : ℕ) [NeZero m] : (cycleLaplacian m).PosSemidef := by
  simpa only [cycleLaplacian,conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (cycleIncidence m)

lemma cycleLaplacian_energy (m : ℕ) [NeZero m] (f : ZMod m→ℝ) :
    dotProduct f (cycleLaplacian m*ᵥf)=∑ i : ZMod m,(f (i+1)-f i)^2 := by
  rw [cycleLaplacian,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp only [dotProduct,cycleIncidence_mulVec,pow_two]

lemma cycle_step_constant (m : ℕ) [NeZero m] (f : ZMod m→ℝ)
    (hf : ∀ i : ZMod m,f (i+1)=f i) : ∀ i : ZMod m,f i=f 0 := by
  have hnat (n : ℕ) : f (n:ZMod m)=f 0 := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_add,Nat.cast_one] using (hf (n:ZMod m)).trans ih
  intro i
  simpa only [ZMod.natCast_zmod_val] using hnat i.val

lemma cycleLaplacian_energy_zero_iff (m : ℕ) [NeZero m] (f : ZMod m→ℝ) :
    dotProduct f (cycleLaplacian m*ᵥf)=0 ↔ ∀ i : ZMod m,f i=f 0 := by
  classical
  rw [cycleLaplacian_energy]
  constructor
  · intro he
    have hz : ∀ i : ZMod m,(f (i+1)-f i)^2=0 :=
      fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he i (mem_univ i)
    apply cycle_step_constant m f
    intro i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz i))
  · intro hf
    simp only [hf,sub_self,zero_pow (by decide : 2≠0),sum_const_zero]

lemma cycle_two_energy (f : ZMod 2→ℝ) :
    dotProduct f (cycleLaplacian 2*ᵥf)=2*(f 1-f 0)^2 := by
  rw [cycleLaplacian_energy]
  have he : (univ:Finset (ZMod 2))={0,1} := by decide
  rw [he,sum_insert (by decide : (0:ZMod 2)∉({1}:Finset (ZMod 2))),sum_singleton]
  simp only [zero_add,show (1:ZMod 2)+1=0 by decide]
  ring

end WP.V5.CoefficientsVolume.GraphCycleLowCount
