import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.AngleMonotonicity

/-! Finite real interval grids for the OWN antitone-in-angle uniform upgrade.
The sequence index is not assumed monotone and no coefficient rate is inserted. -/
noncomputable section
open Set
namespace WP.V5.Brownian.BC.CompactCoefficient

def gridPoint (a d : ℝ) (i : ℕ) : ℝ := a+d*(i:ℝ)

theorem gridPoint_mem_Icc (a b d : ℝ) (M i : ℕ) (hd : 0≤d)
    (hspan : d*(M:ℝ)=b-a) (hi : i≤M) : gridPoint a d i∈Icc a b := by
  have hiR : (i:ℝ)≤M := by exact_mod_cast hi
  have h0 : 0≤d*(i:ℝ) := mul_nonneg hd (Nat.cast_nonneg _)
  have hle := mul_le_mul_of_nonneg_left hiR hd
  change a≤a+d*(i:ℝ) ∧ a+d*(i:ℝ)≤b
  constructor <;> linarith

theorem gridPoint_gap (a d : ℝ) (i : ℕ) : gridPoint a d (i+1)-gridPoint a d i=d := by
  simp only [gridPoint,Nat.cast_add,Nat.cast_one]
  ring

theorem finite_grid_bracket (a b d x : ℝ) (M : ℕ) (hM : 0<M) (hd : 0<d)
    (hspan : d*(M:ℝ)=b-a) (hx : x∈Icc a b) :
    ∃ i : ℕ, i<M ∧ gridPoint a d i≤x ∧ x≤gridPoint a d (i+1) := by
  let u : ℝ := (x-a)/d
  have hu : 0≤u := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have huM : u≤(M:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [hx.2,hspan]
  have hfM : Nat.floor u≤M := by
    exact_mod_cast (le_trans (Nat.floor_le hu) huM)
  let i : ℕ := min (Nat.floor u) (M-1)
  have hiM : i<M := by
    have hi := Nat.min_le_right (Nat.floor u) (M-1)
    dsimp [i]
    omega
  have hbr : (i:ℝ)≤u ∧ u≤(i:ℝ)+1 := by
    by_cases hf : Nat.floor u<M
    · have hi : i=Nat.floor u := by dsimp [i]; exact min_eq_left (by omega)
      rw [hi]
      exact ⟨Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩
    · have hfe : Nat.floor u=M := by omega
      have hi : i=M-1 := by dsimp [i]; rw [hfe]; exact min_eq_right (Nat.sub_le _ _)
      have hue : u=(M:ℝ) := le_antisymm huM (by simpa only [hfe] using Nat.floor_le hu)
      rw [hi,hue,Nat.cast_sub (by omega : 1≤M),Nat.cast_one]
      constructor <;> linarith
  refine ⟨i,hiM,?_,?_⟩
  · have h := (le_div_iff₀ hd).mp hbr.1
    change a+d*(i:ℝ)≤x
    nlinarith
  · have h := (div_le_iff₀ hd).mp hbr.2
    change x≤a+d*((i+1:ℕ):ℝ)
    push_cast
    nlinarith

end WP.V5.Brownian.BC.CompactCoefficient
