import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! Unwrapping consecutive physical contour abscissae of period one. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.BC

/-- Lift each successive representative to the first strict increase.
Only an integral period is added to a physical representative. -/
def liftContourAbscissas (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | i+1 => x (i+1) + ((⌊liftContourAbscissas x i - x (i+1)⌋ : ℤ) + 1 : ℤ)

theorem liftContourAbscissas_int_add (x : ℕ → ℝ) (i : ℕ) :
    ∃ k : ℤ, liftContourAbscissas x i = x i + k := by
  cases i with
  | zero => exact ⟨0,by simp [liftContourAbscissas]⟩
  | succ i => exact ⟨⌊liftContourAbscissas x i - x (i+1)⌋+1,rfl⟩

/-- Each successive chosen representative lies at most one period later. -/
theorem liftContourAbscissas_next (x : ℕ → ℝ) (i : ℕ) :
    liftContourAbscissas x i < liftContourAbscissas x (i+1) ∧
    liftContourAbscissas x (i+1) ≤ liftContourAbscissas x i+1 := by
  let r := liftContourAbscissas x i - x (i+1)
  have hl := Int.lt_floor_add_one r
  have hu := Int.floor_le r
  simp only [liftContourAbscissas, Int.cast_add, Int.cast_one]
  change liftContourAbscissas x i < x (i+1)+((⌊r⌋:ℝ)+1) ∧
    x (i+1)+((⌊r⌋:ℝ)+1) ≤ liftContourAbscissas x i+1
  dsimp only [r] at hl hu
  constructor <;> linarith only [hl,hu]

theorem strictMono_liftContourAbscissas (x : ℕ → ℝ) : StrictMono (liftContourAbscissas x) :=
  strictMono_nat_of_lt_succ (fun i => (liftContourAbscissas_next x i).1)

private theorem contour_fract_injOn_unit_period (a : ℝ) : InjOn Int.fract (Ioc a (a+1)) := by
  intro u hu v hv he
  let k : ℤ := ⌊u⌋-⌊v⌋
  have hk : (k:ℝ) = u-v := by
    dsimp only [k]
    rw [Int.cast_sub]
    change u-(⌊u⌋:ℝ) = v-(⌊v⌋:ℝ) at he
    linarith only [he]
  have hl : (-1:ℝ) < (k:ℝ) := by rw [hk]; linarith only [hu.1,hv.2]
  have hr : (k:ℝ) < 1 := by rw [hk]; linarith only [hu.2,hv.1]
  have hl' : -1 < k := by exact_mod_cast hl
  have hr' : k < 1 := by exact_mod_cast hr
  have hZero : k = 0 := by omega
  rw [hZero,Int.cast_zero] at hk
  linarith only [hk]

/-- The increasing lift agrees with any actual next endpoint in its
first positive period. -/
theorem liftContourAbscissas_next_unique (x : ℕ → ℝ) (i : ℕ) (z : ℝ)
    (hz : z ∈ Ioc (liftContourAbscissas x i) (liftContourAbscissas x i+1))
    (hEq : Int.fract z = Int.fract (x (i+1))) :
    liftContourAbscissas x (i+1) = z := by
  obtain ⟨k,hk⟩ := liftContourAbscissas_int_add x (i+1)
  apply contour_fract_injOn_unit_period _ (liftContourAbscissas_next x i) hz
  rw [hk,Int.fract_add_intCast,hEq]

/-- The physical lift depends measurably on the jointly varying
finite labels. -/
theorem measurable_liftContourAbscissas {T : Type*} [MeasurableSpace T]
    (x : T → ℕ → ℝ) (hx : ∀ i, Measurable (fun t => x t i)) (i : ℕ) :
    Measurable (fun t => liftContourAbscissas (x t) i) := by
  induction i with
  | zero => exact hx 0
  | succ i ih =>
    have hf := Int.measurable_floor.comp (ih.sub (hx (i+1)))
    have hg : Measurable (fun t => (((⌊liftContourAbscissas (x t) i - x t (i+1)⌋ : ℤ) + 1 : ℤ) : ℝ)) :=
      (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (hf.add measurable_const)
    exact (hx (i+1)).add hg

private theorem mem_one_open_contour_leg (x : ℕ → ℝ) (n : ℕ) (z : ℝ)
    (hFirst : x 0 < z) (hLast : z < x n) (hAvoid : ∀ i ≤ n, z ≠ x i) :
    z ∈ ⋃ i : Fin n, Ioo (x i.val) (x (i.val+1)) := by
  induction n with
  | zero => exact (lt_asymm hFirst hLast).elim
  | succ n ih =>
    by_cases h : z < x n
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (ih h (fun i hi => hAvoid i (Nat.le.step hi)))
      exact mem_iUnion.mpr ⟨i.castSucc,hi⟩
    · have hz := lt_of_le_of_ne (le_of_not_gt h) (hAvoid n (Nat.le_succ n)).symm
      exact mem_iUnion.mpr ⟨Fin.last n, hz, hLast⟩

/-- Disjoint physical visits modulo the period force the glued increasing
clock to wind exactly once around the actual developed boundary. Endpoints
are ignored by the injectivity test, since adjacent legs share them. -/
theorem contour_period_eq_one (x : ℕ → ℝ) (n : ℕ)
    (hIncreasing : x 0 < x n) (hClosure : ∃ k : ℤ, x n = x 0+k)
    (hUnique : InjOn Int.fract (⋃ i : Fin n, Ioo (x i.val) (x (i.val+1)))) :
    x n = x 0+1 := by
  classical
  obtain ⟨k,hk⟩ := hClosure
  have hpos : 0 < k := by
    rw [hk] at hIncreasing
    exact Int.cast_pos.mp (by linarith only [hIncreasing] : 0 < (k:ℝ))
  by_cases h : k = 1
  · simp [hk,h]
  have hTwo : 2 ≤ k := by omega
  have hxn : x 0+2 ≤ x n := by
    rw [hk]
    have hr : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hTwo
    linarith only [hr]
  let B := (Finset.range (n+1)).image x ∪ (Finset.range (n+1)).image (fun i => x i-1)
  obtain ⟨z,hz,hNot⟩ := (Set.Ioo_infinite (show x 0 < x 0+1 by linarith)).exists_notMem_finset B
  have h0 (i : ℕ) (hi : i ≤ n) : z ≠ x i := by
    intro eq
    apply hNot
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),eq.symm⟩)
  have h1 (i : ℕ) (hi : i ≤ n) : z+1 ≠ x i := by
    intro eq
    apply hNot
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),by linarith only [eq]⟩)
  have hz0 := mem_one_open_contour_leg x n z hz.1 (by linarith only [hz.2,hxn]) h0
  have hz1 := mem_one_open_contour_leg x n (z+1) (by linarith only [hz.1])
    (by linarith only [hz.2,hxn]) h1
  have heq := hUnique hz0 hz1 (Int.fract_add_one z).symm
  linarith only [heq]

/-- Between two directed visits the physical clock runs linearly in
abscissa. The argument is in unnormalized visit steps. -/
def interpolateContourAbscissas (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  let i := ⌊u⌋₊
  x i+(x (i+1)-x i)*(u-i)

@[simp]
theorem interpolateContourAbscissas_at_integer (x : ℕ → ℝ) (i : ℕ) :
    interpolateContourAbscissas x (i:ℝ) = x i := by
  simp [interpolateContourAbscissas]

private theorem interpolateContourAbscissas_bounds (x : ℕ → ℝ) (hx : StrictMono x)
    (u : ℝ) (hu : 0 ≤ u) :
    x ⌊u⌋₊ ≤ interpolateContourAbscissas x u ∧
    interpolateContourAbscissas x u < x (⌊u⌋₊+1) := by
  let i := ⌊u⌋₊
  have hi : (i:ℝ) ≤ u := Nat.floor_le hu
  have hi' : u < (i:ℝ)+1 := Nat.lt_floor_add_one u
  have hΔ : 0 < x (i+1)-x i := sub_pos.mpr (hx (Nat.lt_succ_self i))
  change x i ≤ x i+(x (i+1)-x i)*(u-i) ∧ x i+(x (i+1)-x i)*(u-i) < x (i+1)
  refine ⟨le_add_of_nonneg_right (mul_nonneg hΔ.le (sub_nonneg.mpr hi)),?_⟩
  calc
    _ < x i+(x (i+1)-x i)*1 := by
      gcongr
      linarith only [hi']
    _ = _ := by ring

/-- Linear interpolation between the lifted abscissae strictly increases
throughout the normalized contour. -/
theorem strictMonoOn_interpolateContourAbscissas (x : ℕ → ℝ) (hx : StrictMono x) :
    StrictMonoOn (interpolateContourAbscissas x) (Ici 0) := by
  intro u hu v hv hUV
  let i := ⌊u⌋₊
  let j := ⌊v⌋₊
  have hij : i ≤ j := Nat.floor_mono hUV.le
  by_cases heq : i = j
  · have hΔ : 0 < x (i+1)-x i := sub_pos.mpr (hx (Nat.lt_succ_self i))
    change x i+(x (i+1)-x i)*(u-i) < x j+(x (j+1)-x j)*(v-j)
    rw [←heq]
    gcongr
  · have h1 := (interpolateContourAbscissas_bounds x hx u hu).2
    have h2 := (interpolateContourAbscissas_bounds x hx v hv).1
    have h3 := hx.monotone (Nat.succ_le_of_lt (lt_of_le_of_ne hij heq))
    exact h1.trans_le (h3.trans h2)

/-- The actual piecewise affine abscissa can be read jointly in the
finite physical labels and in a measurable clock time. -/
theorem measurable_interpolateContourAbscissas {T : Type*} [MeasurableSpace T]
    (x : T → ℕ → ℝ) (hx : ∀ i, Measurable (fun t => x t i)) (u : T → ℝ) (hu : Measurable u) :
    Measurable (fun t => interpolateContourAbscissas (x t) (u t)) := by
  have hX : Measurable (fun p : T × ℕ => x p.1 p.2) := measurable_from_prod_countable_left hx
  have hi := Nat.measurable_floor.comp hu
  have hi' : Measurable (fun t => ⌊u t⌋₊+1) := hi.add measurable_const
  have h1 := hX.comp (measurable_id.prodMk hi)
  have h2 := hX.comp (measurable_id.prodMk hi')
  have hR : Measurable (fun t => (⌊u t⌋₊:ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hi
  exact h1.add ((h2.sub h1).mul (hu.sub hR))

end WP.V5.Brownian.BC
