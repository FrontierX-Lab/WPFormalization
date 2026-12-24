import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicNormDomains
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Signed actual half-plane sectors for freely reduced A/B words. Adjacent
powers of the same generator have the same sign in a reduced letter word. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open scoped UpperHalfPlane MatrixGroups

/-- `true` selects A, `false` selects B. -/
def sourceGenerator (w : ℝ) (a : Bool) : SL(2,ℝ) := if a then parabolicA w else parabolicB w

def sourceLetter (w : ℝ) (p : Bool×Bool) : SL(2,ℝ) :=
  (sourceGenerator w p.1)^(if p.2 then (1:ℤ) else -1)

def signedCoordinate (a : Bool) (z : ℍ) : ℝ :=
  if a then z.re else -((z:ℂ)⁻¹).re

def letterSign (b : Bool) : ℝ := if b then 1 else -1

def WordSector (w : ℝ) (p : Bool×Bool) (z : ℍ) : Prop :=
  w-1 ≤ letterSign p.2*signedCoordinate p.1 z

lemma parabolicB_inv_coe_smul (t : ℝ) (z : ℍ) :
    (((parabolicB t • z : ℍ):ℂ))⁻¹=(z:ℂ)⁻¹-(t:ℂ) := by
  rw [parabolicB_coe_smul_inv,inv_inv]

lemma signed_coordinate_letter (w : ℝ) (p : Bool×Bool) (z : ℍ) :
    letterSign p.2*signedCoordinate p.1 (sourceLetter w p • z)=
      letterSign p.2*signedCoordinate p.1 z+w := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  all_goals unfold sourceLetter sourceGenerator letterSign signedCoordinate
  all_goals simp only [Bool.false_eq_true,↓reduceIte, zpow_one]
  · rw [parabolicB_zpow,parabolicB_inv_coe_smul]
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul,Complex.sub_re,Complex.ofReal_re]
    ring
  · rw [parabolicB_inv_coe_smul]
    simp only [Complex.sub_re,Complex.ofReal_re]
    ring
  · rw [parabolicA_zpow]
    change -1*((((parabolicA (((-1:ℤ):ℝ)*w)) • z:ℍ):ℂ).re)= -1*z.re+w
    rw [parabolicA_coe_smul]
    simp only [Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re,Int.cast_neg,Int.cast_one]
    ring
  · change 1*((((parabolicA w) • z:ℍ):ℂ).re)=1*z.re+w
    rw [parabolicA_coe_smul]
    simp only [Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re,one_mul]

lemma sector_norm_coordinate (w : ℝ) (p : Bool×Bool) (z : ℍ)
    (h : WordSector w p z) :
    w-1 ≤ ‖(if p.1 then (z:ℂ) else (z:ℂ)⁻¹)‖ := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b
  all_goals unfold WordSector letterSign signedCoordinate at h
  all_goals simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,neg_neg] at h ⊢
  · exact h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · exact h.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  · exact h.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  · exact h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

lemma opposite_coordinate_small (w : ℝ) (hw : 2 < w) (p : Bool×Bool)
    (z : ℍ) (h : WordSector w p z) :
    |signedCoordinate (!p.1) z| ≤ 1 := by
  have hn:=sector_norm_coordinate w p z h
  have hi : (w-1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv : ‖(if p.1 then (z:ℂ) else (z:ℂ)⁻¹)‖⁻¹ ≤ (w-1)⁻¹ :=
    inv_anti₀ (by linarith) hn
  rcases p with ⟨a,b⟩
  cases a
  · simp only [Bool.false_eq_true,↓reduceIte,norm_inv,inv_inv] at hinv
    unfold signedCoordinate
    simp only [Bool.not_false,↓reduceIte]
    exact (Complex.abs_re_le_norm _).trans (hinv.trans hi)
  · simp only [↓reduceIte,←norm_inv] at hinv
    unfold signedCoordinate
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hinv.trans hi)

lemma sector_after_letter (w : ℝ) (p : Bool×Bool) (z : ℍ)
    (hz : |signedCoordinate p.1 z| ≤ 1) : WordSector w p (sourceLetter w p • z) := by
  unfold WordSector
  rw [signed_coordinate_letter]
  have hc:=abs_le.mp hz
  rcases p with ⟨a,b⟩
  cases b <;> unfold letterSign <;> simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul,one_mul]
  all_goals linarith

lemma sector_after_same_letter (w : ℝ) (hw : 2 < w) (p : Bool×Bool) (z : ℍ)
    (hz : WordSector w p z) : WordSector w p (sourceLetter w p • z) := by
  unfold WordSector at hz ⊢
  rw [signed_coordinate_letter]
  linarith

end WP.V5.Spectral.FunnelPingPongProof
