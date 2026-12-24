import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionWaistExterior
import Mathlib.Data.List.Chain

/-! All actual reflected copies of an interior point avoid the open disk
of the literal third axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.SchulzeReflection

private def reflectedChamberPoint : ℍ := ⟨⟨1 / 2,2⟩,by norm_num⟩

private def mirrorAt (s : ℝ) (j : Fin 3) : GL (Fin 2) ℝ := ![mirror3,mirror1 s,mirror2] j

private def mirrorExterior (s : ℝ) (j : Fin 3) : Set ℍ :=
  ![{z : ℍ | z.re < 0},
    {z : ℍ | (z.re - radius s)^2 + z.im^2 < radius s ^ 2},
    {z : ℍ | 1 < z.re}] j

private theorem mirrorAt_involution (s : ℝ) (j : Fin 3) :
    mirrorAt s j * mirrorAt s j = 1 := by
  fin_cases j
  · exact mirror3_sq
  · exact mirror1_sq s
  · exact mirror2_sq

private theorem mirror_circle_real_bounds (s : ℝ) {z : ℍ}
    (hz : z ∈ mirrorExterior s 1) : 0 < z.re ∧ z.re < 2 * radius s := by
  let R := radius s
  change (z.re - R)^2 + z.im^2 < R^2 at hz
  have hSq : (z.re - R)^2 < R^2 :=
    (le_add_of_nonneg_right (sq_nonneg z.im)).trans_lt hz
  have hAbs : |z.re - R| < R := by
    apply (sq_lt_sq₀ (abs_nonneg _) (radius_pos s).le).mp
    rwa [sq_abs]
  obtain ⟨hL,hR⟩ := abs_lt.mp hAbs
  constructor <;> linarith

private theorem mirror1_maps_exterior_side (s : ℝ) (z : ℍ)
    (h : radius s ^ 2 < (z.re - radius s) ^ 2 + z.im ^ 2) :
    mirror1 s • z ∈ mirrorExterior s 1 := by
  change ((mirror1 s • z).re - radius s)^2 + (mirror1 s • z).im^2 < radius s ^ 2
  rw [mirror1_circle_distance_sq]
  have hR := sq_pos_of_pos (radius_pos s)
  apply (div_lt_iff₀ (hR.trans h)).mpr
  calc
    radius s ^ 4 = radius s ^ 2 * radius s ^ 2 := by ring
    _ < radius s ^ 2 * ((z.re - radius s) ^ 2 + z.im ^ 2) := mul_lt_mul_of_pos_left h hR

private theorem mirrorAt_sends_chamberPoint (s : ℝ) (hs : 0 < s) (i : Fin 3) :
    mirrorAt s i • reflectedChamberPoint ∈ mirrorExterior s i := by
  fin_cases i
  · change (mirror3 • reflectedChamberPoint).re < 0
    rw [mirror3_real]
    norm_num [reflectedChamberPoint]
  · apply mirror1_maps_exterior_side
    change radius s ^ 2 < (1 / 2 - radius s)^2 + (2 : ℝ)^2
    nlinarith [radius_pos s, radius_lt_half s hs]
  · change 1 < (mirror2 • reflectedChamberPoint).re
    rw [(mirror2_real_imag _).1]
    norm_num [reflectedChamberPoint]

private theorem mirrorAt_sends_other_exterior (s : ℝ) (hs : 0 < s)
    (i j : Fin 3) (hij : i ≠ j) {z : ℍ} (hz : z ∈ mirrorExterior s j) :
    mirrorAt s i • z ∈ mirrorExterior s i := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · change (mirror3 • z).re < 0
    rw [mirror3_real]
    exact neg_neg_of_pos (mirror_circle_real_bounds s hz).1
  · change 1 < z.re at hz
    change (mirror3 • z).re < 0
    rw [mirror3_real]
    exact neg_neg_of_pos (zero_lt_one.trans hz)
  · change z.re < 0 at hz
    apply mirror1_maps_exterior_side
    have hR := radius_pos s
    nlinarith [mul_pos (neg_pos.mpr hz) hR,sq_nonneg z.re,sq_nonneg z.im]
  · exact (hij rfl).elim
  · change 1 < z.re at hz
    apply mirror1_maps_exterior_side
    have h := radius_lt_half s hs
    have hR := radius_pos s
    have hIm := sq_nonneg z.im
    have hAbs : radius s < z.re - radius s := by linarith
    have hSq := (sq_lt_sq₀ hR.le (hR.trans hAbs).le).mpr hAbs
    linarith
  · change z.re < 0 at hz
    change 1 < (mirror2 • z).re
    rw [(mirror2_real_imag _).1]
    linarith
  · change 1 < (mirror2 • z).re
    rw [(mirror2_real_imag _).1]
    linarith [(mirror_circle_real_bounds s hz).2,radius_lt_half s hs]
  · exact (hij rfl).elim

private def mirrorWord (s : ℝ) (w : List (Fin 3)) : GL (Fin 2) ℝ :=
  (w.map (mirrorAt s)).prod

private theorem mirrorWord_cons (s : ℝ) (i : Fin 3) (w : List (Fin 3)) :
    mirrorWord s (i :: w) = mirrorAt s i * mirrorWord s w := rfl

private theorem reduced_mirrorWord_enters_exterior (s : ℝ) (hs : 0 < s)
    (i : Fin 3) (w : List (Fin 3)) (hw : List.IsChain (· ≠ ·) (i :: w)) :
    mirrorWord s (i :: w) • reflectedChamberPoint ∈ mirrorExterior s i := by
  induction w generalizing i with
  | nil =>
    simpa only [mirrorWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      mirrorAt_sends_chamberPoint s hs i
  | cons j w ih =>
    obtain ⟨hij,hTail⟩ := List.isChain_cons_cons.mp hw
    rw [mirrorWord_cons,mul_smul]
    exact mirrorAt_sends_other_exterior s hs i j hij (ih j hTail)

private theorem reduced_mirrorWord_avoids_waist_disk (s : ℝ) (hs : 0 < s)
    (w : List (Fin 3)) (hw : List.IsChain (· ≠ ·) w) :
    mirrorWord s w • reflectedChamberPoint ∈ reflectionWaistExterior s := by
  induction w with
  | nil =>
    simp only [mirrorWord,List.map_nil,List.prod_nil,one_smul]
    change 1 - 2 * radius s ≤ ((1 / 2 : ℝ) - 1)^2 + (2 : ℝ)^2
    linarith [radius_pos s]
  | cons i w ih =>
    fin_cases i
    · have hx := reduced_mirrorWord_enters_exterior s hs 0 w hw
      exact mem_reflectionWaistExterior_of_nonpositive_real s _ (LT.lt.le hx : _)
    · rw [mirrorWord_cons,mul_smul]
      exact (mirror1_mem_reflectionWaistExterior_iff s _).mpr (ih hw.tail)
    · rw [mirrorWord_cons,mul_smul]
      exact (mirror2_mem_reflectionWaistExterior_iff s _).mpr (ih hw.tail)

private theorem mirrorWord_reduce (s : ℝ) (w : List (Fin 3)) :
    ∃ v : List (Fin 3), List.IsChain (· ≠ ·) v ∧ mirrorWord s v = mirrorWord s w := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons i w ih =>
    obtain ⟨v,hv,he⟩ := ih
    cases v with
    | nil => exact ⟨[i],by simp,by rw [mirrorWord_cons,mirrorWord_cons,he]⟩
    | cons j v =>
      by_cases hij : i = j
      · subst j
        refine ⟨v,hv.tail,?_⟩
        rw [mirrorWord_cons,← he,mirrorWord_cons,← mul_assoc,mirrorAt_involution,one_mul]
      · exact ⟨i :: j :: v,List.isChain_cons_cons.mpr ⟨hij,hv⟩,
          by rw [mirrorWord_cons s i (j :: v),mirrorWord_cons s i w,he]⟩

private theorem mirrorWord_reverse (s : ℝ) (w : List (Fin 3)) :
    mirrorWord s w.reverse = (mirrorWord s w)⁻¹ := by
  induction w with
  | nil => simp [mirrorWord]
  | cons i w ih =>
    have hInv : (mirrorAt s i)⁻¹ = mirrorAt s i :=
      inv_eq_of_mul_eq_one_left (mirrorAt_involution s i)
    simpa only [List.reverse_cons,mirrorWord,List.map_append,List.prod_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_inv_rev,hInv] using
      congrArg (fun g => g * mirrorAt s i) ih

private theorem exists_mirrorWord_of_mem_closure (s : ℝ) (g : GL (Fin 2) ℝ)
    (hg : g ∈ Subgroup.closure (range (mirrorAt s))) :
    ∃ w : List (Fin 3), mirrorWord s w = g := by
  let M : Subgroup (GL (Fin 2) ℝ) := {
    carrier := {g | ∃ w : List (Fin 3), mirrorWord s w = g}
    one_mem' := ⟨[],rfl⟩
    mul_mem' := by
      rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨a ++ b,by simp only [mirrorWord,List.map_append,List.prod_append]⟩
    inv_mem' := by
      rintro x ⟨a,rfl⟩
      exact ⟨a.reverse,mirrorWord_reverse s a⟩ }
  have hSub : Subgroup.closure (range (mirrorAt s)) ≤ M := by
    apply (Subgroup.closure_le M).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨[i],by simp [mirrorWord]⟩
  exact hSub hg

/-- The entire orbit of the fixed physical chamber interior point under
the normalized source group avoids the true open third-axis disk. -/
theorem exists_normalized_source_orbit_inside_actual_waist_exterior (s : ℝ) (hs : 0 < s) :
    ∃ p : ℍ, ∀ g ∈ sourceGroup s, g • p ∈ reflectionWaistExterior s := by
  refine ⟨reflectedChamberPoint,?_⟩
  intro g hg
  let M := Subgroup.closure (range (mirrorAt s))
  have hSub : sourceGroup s ≤ M := by
    apply (Subgroup.closure_le M).mpr
    have h (i : Fin 3) : mirrorAt s i ∈ M := Subgroup.subset_closure (mem_range_self i)
    intro a ha
    rcases mem_insert_iff.mp ha with rfl | hA
    · exact M.mul_mem (h 0) (h 2)
    · obtain rfl := mem_singleton_iff.mp hA
      exact M.mul_mem (h 1) (h 0)
  obtain ⟨w,rfl⟩ := exists_mirrorWord_of_mem_closure s g (hSub hg)
  obtain ⟨v,hv,he⟩ := mirrorWord_reduce s w
  rw [← he]
  exact reduced_mirrorWord_avoids_waist_disk s hs v hv

end WP.V5.Spectral.SchulzeExact
