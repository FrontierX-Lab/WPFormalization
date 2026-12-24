import Papers.WP.Proof.Coefficients.AdjacentDiscreteSecants
import Mathlib.Analysis.Convex.Function

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.SaddleExtension
open Set

def discreteSlope (v : ℕ→ℝ) (i : ℕ) : ℝ := v (i+1)-v i

def supportLine (v : ℕ→ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  v i+(x-i)*discreteSlope v i

def naturalMesh (v : ℕ→ℝ) (x : ℝ) : ℝ :=
  let k : ℕ := ⌊x⌋₊
  let w : ℝ := x-k
  (1-w)*v k+w*v (k+1)

lemma grid_support_right (v : ℕ→ℝ) (N i : ℕ)
    (hm : AntitoneOn (discreteSlope v) (Iio N)) (hi : i < N) :
    ∀ n : ℕ,i+n ≤ N → v (i+n) ≤ v i+(n:ℝ)*discreteSlope v i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hs := hm hi (show i+n < N by omega) (show i ≤ i+n by omega)
    have hh := ih (by omega)
    dsimp only [discreteSlope] at hs
    simp only [Nat.cast_add,Nat.cast_one]
    have he : i+(n+1)=i+n+1 := by omega
    rw [he]
    dsimp only [discreteSlope] at hh ⊢
    nlinarith

lemma grid_support_left (v : ℕ→ℝ) (N i : ℕ)
    (hm : AntitoneOn (discreteSlope v) (Iio N)) (hi : i < N) :
    ∀ n j : ℕ,j+n ≤ i → v j+(n:ℝ)*discreteSlope v i ≤ v (j+n) := by
  intro n
  induction n with
  | zero => intro j _;simp
  | succ n ih =>
    intro j hn
    have hs := hm (show j+n < N by omega) hi (show j+n ≤ i by omega)
    have hh := ih j (by omega)
    dsimp only [discreteSlope] at hs
    simp only [Nat.cast_add,Nat.cast_one]
    have he : j+(n+1)=j+n+1 := by omega
    rw [he]
    dsimp only [discreteSlope] at hh ⊢
    nlinarith

lemma support_grid (v : ℕ→ℝ) (N : ℕ)
    (hm : AntitoneOn (discreteSlope v) (Iio N)) (i : ℕ) (hi : i < N)
    (j : ℕ) (hj : j ≤ N) : v j ≤ supportLine v i j := by
  rcases le_total i j with hij | hji
  · have hh := grid_support_right v N i hm hi (j-i) (by omega)
    rw [Nat.add_sub_of_le hij,Nat.cast_sub hij] at hh
    exact hh
  · have hh := grid_support_left v N i hm hi (i-j) j (by omega)
    rw [Nat.add_sub_of_le hji,Nat.cast_sub hji] at hh
    dsimp only [supportLine]
    nlinarith

lemma naturalMesh_nat (v : ℕ→ℝ) (k : ℕ) : naturalMesh v k=v k := by
  simp [naturalMesh]

lemma naturalMesh_support (v : ℕ→ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hm : AntitoneOn (discreteSlope v) (Iio N))
    (x : ℝ) (hx : x∈Icc (0:ℝ) N) (i : ℕ) (hi : i < N) :
    naturalMesh v x ≤ supportLine v i x := by
  let k : ℕ := ⌊x⌋₊
  have hkx : (k:ℝ) ≤ x := Nat.floor_le hx.1
  have hk : k ≤ N := by exact_mod_cast (hkx.trans hx.2)
  by_cases he : k=N
  · have hxN : x=N := le_antisymm hx.2 (by simpa only [he] using hkx)
    rw [hxN,naturalMesh_nat]
    exact support_grid v N hm i hi N le_rfl
  · have hkN : k < N := lt_of_le_of_ne hk he
    have hw0 : 0 ≤ x-k := sub_nonneg.mpr hkx
    have hw1 : x-k ≤ 1 := by have := Nat.lt_floor_add_one x;change x < (k:ℝ)+1 at this;linarith
    have h0 := mul_le_mul_of_nonneg_left (support_grid v N hm i hi k hk) (sub_nonneg.mpr hw1)
    have h1 := mul_le_mul_of_nonneg_left (support_grid v N hm i hi (k+1) (by omega)) hw0
    dsimp only [naturalMesh]
    change (1-(x-(k:ℝ)))*v k+(x-(k:ℝ))*v (k+1) ≤ _
    dsimp only [supportLine] at h0 h1 ⊢
    push_cast at h1
    nlinarith only [add_le_add h0 h1]

lemma naturalMesh_touches (v : ℕ→ℝ) (N : ℕ) (hN : 1 ≤ N)
    (x : ℝ) (hx : x∈Icc (0:ℝ) N) :
    ∃ i : ℕ,i < N ∧ naturalMesh v x=supportLine v i x := by
  let k : ℕ := ⌊x⌋₊
  have hkx : (k:ℝ) ≤ x := Nat.floor_le hx.1
  have hk : k ≤ N := by exact_mod_cast (hkx.trans hx.2)
  by_cases he : k=N
  · have hxN : x=N := le_antisymm hx.2 (by simpa only [he] using hkx)
    refine ⟨N-1,by omega,?_⟩
    rw [hxN,naturalMesh_nat]
    have hsucc : N-1+1=N := by omega
    dsimp only [supportLine,discreteSlope]
    rw [hsucc,Nat.cast_sub hN]
    push_cast
    ring
  · refine ⟨k,lt_of_le_of_ne hk he,?_⟩
    change (1-(x-(k:ℝ)))*v k+(x-(k:ℝ))*v (k+1)=_
    dsimp only [supportLine,discreteSlope]
    ring

lemma naturalMesh_concave (v : ℕ→ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hm : AntitoneOn (discreteSlope v) (Iio N)) :
    ConcaveOn ℝ (Icc (0:ℝ) N) (naturalMesh v) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (0:ℝ) (N:ℝ)) hx hy ha hb hab
  obtain ⟨i,hi,he⟩ := naturalMesh_touches v N hN _ hz
  rw [he]
  have h1 := mul_le_mul_of_nonneg_left (naturalMesh_support v N hN hm x hx i hi) ha
  have h2 := mul_le_mul_of_nonneg_left (naturalMesh_support v N hN hm y hy i hi) hb
  simp only [smul_eq_mul] at *
  calc
    _ ≤ a*supportLine v i x+b*supportLine v i y := add_le_add h1 h2
    _ = (a+b)*v i+(a*x+b*y-(a+b)*(i:ℝ))*discreteSlope v i := by dsimp only [supportLine];ring
    _ = supportLine v i (a*x+b*y) := by rw [hab];dsimp only [supportLine];ring

end WP.V5.CoefficientsVolume.SaddleExtension
