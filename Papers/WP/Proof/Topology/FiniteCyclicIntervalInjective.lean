import Papers.WP.Proof.External.FiniteCyclicIntervalGeometry
import Mathlib.Tactic

/-!
# Injectivity of the finite cyclic subdivision coordinate

The coordinate `(j + s) / m` on the additive circle has exactly the
identifications imposed by the endpoint relation.  Interior adjacent endpoints
and the final-to-first endpoint identification are handled separately; no
assumption beyond `0 < m` is used.
-/

namespace WP.External.FiniteCyclicIntervalGeometry

private lemma coordinate_nonneg {m : ℕ} (p : Fin m × unitInterval) :
    0 ≤ (p.1.val : ℝ) + (p.2 : ℝ) := by
  exact add_nonneg (Nat.cast_nonneg _) p.2.property.1

private lemma coordinate_le {m : ℕ} (p : Fin m × unitInterval) :
    (p.1.val : ℝ) + (p.2 : ℝ) ≤ (m : ℝ) := by
  have hj : (p.1.val : ℝ) + 1 ≤ m := by exact_mod_cast p.1.isLt
  have hs := p.2.property.2
  linarith

private lemma quot_eq_of_coordinate_eq {m : ℕ} (hm : 0 < m)
    (p q : Fin m × unitInterval)
    (h : (p.1.val : ℝ) + (p.2 : ℝ) = (q.1.val : ℝ) + (q.2 : ℝ)) :
    Quot.mk (endpointRelation m hm) p = Quot.mk _ q := by
  rcases p with ⟨j, s⟩
  rcases q with ⟨k, t⟩
  dsimp at h ⊢
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have ht1 := t.property.2
  rcases lt_trichotomy j.val k.val with hjk | hjk | hjk
  · have hjkR : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hjk
    have hst : (s : ℝ) = 1 := by linarith
    have htt : (t : ℝ) = 0 := by linarith
    have hkR : (k.val : ℝ) = j.val + 1 := by linarith
    have hk : k.val = j.val + 1 := by exact_mod_cast hkR
    have hs : s = 1 := Subtype.ext hst
    have ht : t = 0 := Subtype.ext htt
    subst s
    subst t
    apply Quot.sound
    refine ⟨rfl, ?_⟩
    congr 1
    apply Fin.ext
    dsimp [next]
    rw [← hk, Nat.mod_eq_of_lt k.isLt]
  · have hj : j = k := Fin.ext hjk
    subst k
    have hst : s = t := Subtype.ext (by linarith)
    subst t
    rfl
  · have hjkR : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hjk
    have hst : (s : ℝ) = 0 := by linarith
    have htt : (t : ℝ) = 1 := by linarith
    have hjR : (j.val : ℝ) = k.val + 1 := by linarith
    have hj : j.val = k.val + 1 := by exact_mod_cast hjR
    have hs : s = 0 := Subtype.ext hst
    have ht : t = 1 := Subtype.ext htt
    subst s
    subst t
    symm
    apply Quot.sound
    refine ⟨rfl, ?_⟩
    congr 1
    apply Fin.ext
    dsimp [next]
    rw [← hj, Nat.mod_eq_of_lt j.isLt]

private lemma quot_eq_of_coordinate_endpoints {m : ℕ} (hm : 0 < m)
    (p q : Fin m × unitInterval)
    (hp : (p.1.val : ℝ) + (p.2 : ℝ) = m)
    (hq : (q.1.val : ℝ) + (q.2 : ℝ) = 0) :
    Quot.mk (endpointRelation m hm) p = Quot.mk _ q := by
  rcases p with ⟨j,s⟩
  rcases q with ⟨k,t⟩
  dsimp at hp hq ⊢
  have hjR : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have hk0 : (0 : ℝ) ≤ k.val := by positivity
  have hst : (s : ℝ) = 1 := by linarith
  have htt : (t : ℝ) = 0 := by linarith
  have hkR : (k.val : ℝ) = 0 := by linarith
  have hk : k.val = 0 := by exact_mod_cast hkR
  have hjR' : (j.val : ℝ) + 1 = m := by linarith
  have hj : j.val + 1 = m := by exact_mod_cast hjR'
  have hs : s = 1 := Subtype.ext hst
  have ht : t = 0 := Subtype.ext htt
  subst s
  subst t
  apply Quot.sound
  refine ⟨rfl, ?_⟩
  congr 1
  apply Fin.ext
  dsimp [next]
  rw [hk, hj, Nat.mod_self]

/-- The normalized segment coordinate identifies only equal points or the
prescribed endpoint pairs.  This includes the one-segment circle. -/
theorem quot_eq_of_circle_coordinate_eq {m : ℕ} (hm : 0 < m)
    (p q : Fin m × unitInterval)
    (h : (((p.1.val : ℝ) + (p.2 : ℝ)) / (m : ℝ) : AddCircle (1 : ℝ)) =
      (((q.1.val : ℝ) + (q.2 : ℝ)) / (m : ℝ) : AddCircle (1 : ℝ))) :
    Quot.mk (endpointRelation m hm) p = Quot.mk _ q := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℝ := ((p.1.val : ℝ) + (p.2 : ℝ)) / (m : ℝ)
  let b : ℝ := ((q.1.val : ℝ) + (q.2 : ℝ)) / (m : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (coordinate_nonneg p) hmR.le
  have hb0 : 0 ≤ b := div_nonneg (coordinate_nonneg q) hmR.le
  have ha1 : a ≤ 1 := (div_le_one hmR).2 (coordinate_le p)
  have hb1 : b ≤ 1 := (div_le_one hmR).2 (coordinate_le q)
  have hab : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hab
  have hnR : (n : ℝ) = a - b := by simpa only [zsmul_eq_mul, mul_one] using hn
  have hnlo : (-1 : ℤ) ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
  have hnhi : n ≤ (1 : ℤ) := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
  have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · have ha : a = 0 := by norm_num at hnR; linarith
    have hb : b = 1 := by norm_num at hnR; linarith
    symm
    apply quot_eq_of_coordinate_endpoints hm q p
    · exact (div_eq_one_iff_eq hmR.ne').mp hb
    · exact (div_eq_zero_iff).mp ha |>.resolve_right hmR.ne'
  · have hab : a = b := by norm_num at hnR; linarith
    apply quot_eq_of_coordinate_eq hm p q
    exact (div_left_inj' hmR.ne').mp hab
  · have ha : a = 1 := by norm_num at hnR; linarith
    have hb : b = 0 := by norm_num at hnR; linarith
    apply quot_eq_of_coordinate_endpoints hm p q
    · exact (div_eq_one_iff_eq hmR.ne').mp ha
    · exact (div_eq_zero_iff).mp hb |>.resolve_right hmR.ne'

end WP.External.FiniteCyclicIntervalGeometry
