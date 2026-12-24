import Papers.WP.Proof.Topology.CanonicalOrientableBoundaryCircles
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Vendor.SurfaceClassification.Representatives
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Actual C0 half-atlases for the standard orientable polygon quotient
and the literal Euclidean unit two-sphere. -/

/-! The local corner links of the literal standard orientable quotient.
The seam goes from the outgoing side of a corner to the incoming side
of the next corner after its actual mate. -/

noncomputable section
set_option autoImplicit false

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm

private def reverseHandleSlot (k : ℕ) : ℕ := (4 - k) % 4

private theorem reverseHandleSlot_lt (k : ℕ) : reverseHandleSlot k < 4 :=
  Nat.mod_lt (4 - k) (by decide)

private theorem reverseHandleSlot_twice (k : Fin 4) :
    reverseHandleSlot (reverseHandleSlot k.val) = k.val := by
  fin_cases k <;> decide

/-- The four closed sectors in a handle have order `0, 3, 2, 1`.
After the handles, the first corner of each boundary block is closed. -/
def closedLinkRank (p b : ℕ) (v : Corner p b) : ℕ :=
  if v.val < 4 * p then
    4 * (v.val / 4) + reverseHandleSlot (v.val % 4)
  else
    4 * p + (v.val - 4 * p) / 3

private theorem closedLinkRank_handle (p b : ℕ) (i : Fin p) (k : Fin 4) :
    closedLinkRank p b (H p b i k) = 4 * i.val + reverseHandleSlot k.val := by
  have hi := i.isLt
  have hk := k.isLt
  have hVal : (H p b i k).val = i.val * 4 + k.val := orientableHandlePosition_val p b i k
  have hSmall : (H p b i k).val < 4 * p := by rw [hVal]; omega
  unfold closedLinkRank
  rw [ite_eq_left hSmall, hVal, show (i.val * 4 + k.val) / 4 = i.val from by omega,
    show (i.val * 4 + k.val) % 4 = k.val from by omega]

private theorem closedLinkRank_boundary (p b : ℕ) (j : Fin b) (k : Fin 3) :
    closedLinkRank p b (B p b j k) = 4 * p + j.val := by
  have hk := k.isLt
  have hVal : (B p b j k).val = 4 * p + j.val * 3 + k.val := orientableBoundaryPosition_val p b j k
  have hLarge : ¬ (B p b j k).val < 4 * p := by rw [hVal]; omega
  unfold closedLinkRank
  rw [ite_eq_right hLarge, hVal, show (4 * p + j.val * 3 + k.val - 4 * p) / 3 = j.val from by omega]

private theorem closedLinkRank_base (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    closedLinkRank p b (base p b hvalid) = 0 := by
  have hv : (base p b hvalid).val = 0 := rfl
  by_cases hp : 0 < 4 * p
  · have hBase : (base p b hvalid).val < 4 * p := by simpa only [hv] using hp
    rw [closedLinkRank, ite_eq_left hBase, hv]
    norm_num [reverseHandleSlot]
  · have hBase : ¬ (base p b hvalid).val < 4 * p := by simpa only [hv] using hp
    rw [closedLinkRank, ite_eq_right hBase, hv]
    omega

private theorem label_boundary_none_iff (p b : ℕ) (j : Fin b) (k : Fin 3) :
    label p b (B p b j k) = none ↔ k = 0 := by
  by_cases hk : k = 0 <;> simp [label_B, hk]

theorem closedLinkRank_lt (p b : ℕ) (v : Corner p b) :
    closedLinkRank p b v < 4 * p + b := by
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · rw [closedLinkRank_handle]
    have hi := i.isLt
    have hk := reverseHandleSlot_lt k.val
    omega
  · rw [closedLinkRank_boundary]
    exact Nat.add_lt_add_left j.isLt _

/-- Each original corner of the closed quotient vertex occurs exactly once. -/
def closedLinkOrder (p b : ℕ) : {v : Corner p b // label p b v = none} ≃ Fin (4 * p + b) :=
  Equiv.ofBijective (fun v => ⟨closedLinkRank p b v.val, closedLinkRank_lt p b v.val⟩)
    ⟨by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ h
      apply Subtype.ext
      have hRank := congrArg Fin.val h
      change closedLinkRank p b v = closedLinkRank p b w at hRank
      rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
      · have hi := i.isLt
        have hk := reverseHandleSlot_lt k.val
        rcases corner_decomposition p b w with ⟨i', k', rfl⟩ | ⟨j', k', rfl⟩
        · rw [closedLinkRank_handle, closedLinkRank_handle] at hRank
          have hk' := reverseHandleSlot_lt k'.val
          have hi' : i = i' := Fin.ext (by omega)
          have he : reverseHandleSlot k.val = reverseHandleSlot k'.val := by omega
          have he' : k = k' := Fin.ext ((reverseHandleSlot_twice k).symm.trans
            ((congrArg reverseHandleSlot he).trans (reverseHandleSlot_twice k')))
          change H p b i k = H p b i' k'
          rw [hi', he']
        · rw [closedLinkRank_handle, closedLinkRank_boundary] at hRank
          omega
      · rcases corner_decomposition p b w with ⟨i', k', rfl⟩ | ⟨j', k', rfl⟩
        · rw [closedLinkRank_boundary, closedLinkRank_handle] at hRank
          have hi' := i'.isLt
          have hk' := reverseHandleSlot_lt k'.val
          omega
        · rw [closedLinkRank_boundary, closedLinkRank_boundary] at hRank
          have hj : j = j' := Fin.ext (by omega)
          have hZero := (label_boundary_none_iff p b j k).mp hv
          have hZero' := (label_boundary_none_iff p b j' k').mp hw
          change B p b j k = B p b j' k'
          rw [hj, hZero, hZero'], by
      intro s
      have hs := s.isLt
      by_cases h : s.val < 4 * p
      · let i : Fin p := ⟨s.val / 4, by omega⟩
        let k : Fin 4 := ⟨s.val % 4, Nat.mod_lt _ (by decide)⟩
        let r : Fin 4 := ⟨reverseHandleSlot k.val, reverseHandleSlot_lt _⟩
        refine ⟨⟨H p b i r, label_H p b i r⟩, Fin.ext ?_⟩
        change closedLinkRank p b (H p b i r) = s.val
        rw [closedLinkRank_handle]
        change 4 * (s.val / 4) + reverseHandleSlot (reverseHandleSlot k.val) = s.val
        rw [reverseHandleSlot_twice]
        dsimp only [k]
        omega
      · let j : Fin b := ⟨s.val - 4 * p, by omega⟩
        refine ⟨⟨B p b j 0, (label_boundary_none_iff p b j 0).mpr rfl⟩, Fin.ext ?_⟩
        change closedLinkRank p b (B p b j 0) = s.val
        rw [closedLinkRank_boundary]
        dsimp only [j]
        omega⟩

private theorem closedLinkRank_after_handle (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (i : Fin p) :
    closedLinkRank p b (next (H p b i 3)) = (4 * i.val + 4) % (4 * p + b) := by
  have hi := i.isLt
  by_cases h : i.val + 1 < p
  · rw [next_H_step p b i ⟨i.val + 1, h⟩ rfl, closedLinkRank_handle,
      Nat.mod_eq_of_lt (by omega : 4 * i.val + 4 < 4 * p + b)]
    change 4 * (i.val + 1) + 0 = 4 * i.val + 4
    omega
  · have hiLast : i.val + 1 = p := by omega
    by_cases hB : 0 < b
    · rw [next_H_boundary p b i ⟨0, hB⟩ hiLast rfl, closedLinkRank_boundary,
        Nat.mod_eq_of_lt (by omega : 4 * i.val + 4 < 4 * p + b)]
      change 4 * p + 0 = 4 * i.val + 4
      omega
    · have hb : b = 0 := by omega
      rw [next_H_wrap p b hvalid i hiLast hb, closedLinkRank_base,
        show 4 * i.val + 4 = 4 * p + b from by omega, Nat.mod_self]

private theorem closedLinkRank_after_boundary (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    closedLinkRank p b (next (B p b j 2)) = (4 * p + j.val + 1) % (4 * p + b) := by
  have hj := j.isLt
  by_cases h : j.val + 1 < b
  · rw [next_B_step p b j ⟨j.val + 1, h⟩ rfl, closedLinkRank_boundary,
      Nat.mod_eq_of_lt (by omega : 4 * p + j.val + 1 < 4 * p + b)]
    change 4 * p + (j.val + 1) = 4 * p + j.val + 1
    omega
  · have hjLast : j.val + 1 = b := by omega
    rw [next_B_wrap p b hvalid j hjLast, closedLinkRank_base,
      show 4 * p + j.val + 1 = 4 * p + b from by omega, Nat.mod_self]

/-- Every closed corner's outgoing ray is paired to the succeeding
sector's incoming ray, including the last-to-first seam. -/
theorem closedLink_next_mate (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (hv : label p b v = none) :
    label p b (next (mate p b v)) = none ∧
      closedLinkRank p b (next (mate p b v)) = (closedLinkRank p b v + 1) % (4 * p + b) := by
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · have hi := i.isLt
    rw [mate_H]
    fin_cases k
    · change label p b (next (H p b i 2)) = none ∧
        closedLinkRank p b (next (H p b i 2)) = (closedLinkRank p b (H p b i 0) + 1) % _
      rw [show next (H p b i 2) = H p b i 3 from next_H_inner p b i (2 : Fin 3),
        label_H, closedLinkRank_handle, closedLinkRank_handle]
      refine ⟨rfl, ?_⟩
      change 4 * i.val + 1 = (4 * i.val + 0 + 1) % (4 * p + b)
      rw [Nat.mod_eq_of_lt (by omega)]
    · change label p b (next (H p b i 3)) = none ∧
        closedLinkRank p b (next (H p b i 3)) = (closedLinkRank p b (H p b i 1) + 1) % _
      refine ⟨label_next_H p b hvalid i, ?_⟩
      rw [closedLinkRank_handle]
      exact closedLinkRank_after_handle p b hvalid i
    · change label p b (next (H p b i 0)) = none ∧
        closedLinkRank p b (next (H p b i 0)) = (closedLinkRank p b (H p b i 2) + 1) % _
      rw [show next (H p b i 0) = H p b i 1 from next_H_inner p b i (0 : Fin 3),
        label_H, closedLinkRank_handle, closedLinkRank_handle]
      refine ⟨rfl, ?_⟩
      change 4 * i.val + 3 = (4 * i.val + 2 + 1) % (4 * p + b)
      rw [Nat.mod_eq_of_lt (by omega)]
    · change label p b (next (H p b i 1)) = none ∧
        closedLinkRank p b (next (H p b i 1)) = (closedLinkRank p b (H p b i 3) + 1) % _
      rw [show next (H p b i 1) = H p b i 2 from next_H_inner p b i (1 : Fin 3),
        label_H, closedLinkRank_handle, closedLinkRank_handle]
      refine ⟨rfl, ?_⟩
      change 4 * i.val + 2 = (4 * i.val + 1 + 1) % (4 * p + b)
      rw [Nat.mod_eq_of_lt (by omega)]
  · have hZero := (label_boundary_none_iff p b j k).mp hv
    subst k
    rw [mate_B]
    change label p b (next (B p b j 2)) = none ∧
      closedLinkRank p b (next (B p b j 2)) = (closedLinkRank p b (B p b j 0) + 1) % _
    exact ⟨label_next_B p b hvalid j, by
      rw [closedLinkRank_after_boundary p b hvalid j, closedLinkRank_boundary]⟩

/-- The only free outgoing rays are the original `h_j` sides. -/
theorem link_mate_fixed_iff (p b : ℕ) (v : Corner p b) :
    mate p b v = v ↔ ∃ j : Fin b, v = B p b j 1 := by
  constructor
  · intro he
    rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
    · rw [mate_H] at he
      have h := congrArg Fin.val he
      simp only [H, orientableHandlePosition_val] at h
      have hNe : (k + 2).val ≠ k.val := by fin_cases k <;> decide
      exact False.elim (hNe (by omega))
    · rw [mate_B] at he
      have h := congrArg Fin.val he
      simp only [B, orientableBoundaryPosition_val] at h
      have hEq : k.rev.val = k.val := by omega
      have hk : k = 1 := by
        fin_cases k
        · exact False.elim ((by decide : ¬ (0 : Fin 3).rev.val = (0 : Fin 3).val) hEq)
        · rfl
        · exact False.elim ((by decide : ¬ (2 : Fin 3).rev.val = (2 : Fin 3).val) hEq)
      exact ⟨j, congrArg (B p b j) hk⟩
  · rintro ⟨j, rfl⟩
    exact mate_B p b j 1

/-- The original free-boundary vertex has precisely these two sectors. -/
theorem boundaryLink_corners (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) (v : Corner p b) :
    cornerPoint p b v = cornerPoint p b (B p b j 1) ↔
      v = B p b j 2 ∨ v = B p b j 1 := by
  rw [cornerPoint_eq_iff p b hvalid]
  constructor
  · intro h
    rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j', k, rfl⟩
    · simp [label_H, label_B] at h
    · fin_cases k
      · simp [label_B] at h
      · have he : j' = j := by simpa [label_B] using h
        exact Or.inr (congrArg (fun u => B p b u 1) he)
      · have he : j' = j := by simpa [label_B] using h
        exact Or.inl (congrArg (fun u => B p b u 2) he)
  · rintro (rfl | rfl)
    · simp [label_B]
    · rfl

/-- The incoming ray of `B j 2` and outgoing ray of `B j 1` are the
two ends of the open link. The middle seam is the genuine `c_j` pairing. -/
theorem boundaryLink_seams (p b : ℕ) (j : Fin b) :
    mate p b (B p b j 1) = B p b j 1 ∧ next (B p b j 1) = B p b j 2 ∧
      mate p b (B p b j 2) ≠ B p b j 2 ∧ next (mate p b (B p b j 2)) = B p b j 1 := by
  have hNe : mate p b (B p b j 2) ≠ B p b j 2 := by
    rw [mate_B]
    intro h
    have he := congrArg Fin.val h
    change 4 * p + j.val * 3 + 0 = 4 * p + j.val * 3 + 2 at he
    omega
  refine ⟨(link_mate_fixed_iff p b _).mpr ⟨j, rfl⟩,
    next_B_inner p b j (1 : Fin 2), hNe, ?_⟩
  rw [mate_B]
  exact next_B_inner p b j (0 : Fin 2)

end WP.Topology.CanonicalOrientableBoundary


/-! Continuous sector parametrizations on the literal stock polygon.
The two horizontal rays of each sector map to the actual incoming and
outgoing arcs. Their seam identity is proved in the original quotient. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

private theorem interval_zero_val : (0 : unitInterval).val = (0 : ℝ) := rfl

private theorem interval_one_val : (1 : unitInterval).val = (1 : ℝ) := rfl

private theorem unitBoundaryPoint_norm (θ : ℝ) :
    ‖(Complex.ClosedUnitDisc.bdyPtOfReal θ).val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.fourierChar.2

private theorem unitBoundaryPoint_val (θ : ℝ) :
    (AddCircle.homeomorphCircle one_ne_zero (θ : AddCircle (1 : ℝ))).val =
        (Complex.ClosedUnitDisc.bdyPtOfReal θ).val := by
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rfl

private theorem continuous_unitBoundaryPoint_val :
    Continuous (fun θ : ℝ => (Complex.ClosedUnitDisc.bdyPtOfReal θ).val) := by
  have h : Continuous (fun θ : ℝ =>
      (AddCircle.homeomorphCircle one_ne_zero (θ : AddCircle (1 : ℝ))).val) :=
    continuous_subtype_val.comp ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp
      (AddCircle.continuous_mk' (1 : ℝ)))
  simpa only [unitBoundaryPoint_val] using h

private theorem unitBoundaryPoint_add_one (θ : ℝ) :
    Complex.ClosedUnitDisc.bdyPtOfReal (θ + 1) = Complex.ClosedUnitDisc.bdyPtOfReal θ := by
  apply Subtype.ext
  simpa only [unitBoundaryPoint_val] using congrArg
    (fun a : AddCircle (1 : ℝ) => (AddCircle.homeomorphCircle one_ne_zero a).val)
    (AddCircle.coe_add_period 1 θ)

private theorem quarterAngle_injective {n : ℕ} (hn : 0 < n) (v w : Fin n)
    {s t : ℝ} (hs : |s| ≤ 1 / 4) (ht : |t| ≤ 1 / 4)
    (h : Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + s) / n) =
      Complex.ClosedUnitDisc.bdyPtOfReal (((w.val : ℝ) + t) / n)) : v = w ∧ s = t := by
  let a : ℝ := ((v.val : ℝ) + s) / n
  let b : ℝ := ((w.val : ℝ) + t) / n
  have hCircle : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    apply Subtype.ext
    simpa only [unitBoundaryPoint_val, a, b] using congrArg Subtype.val h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr hCircle)
  have hkR : (k : ℝ) = a - b := by simpa only [zsmul_eq_mul, mul_one] using hk
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkN : (k : ℝ) * n = ((v.val : ℝ) + s) - ((w.val : ℝ) + t) := by
    rw [hkR]
    dsimp [a, b]
    field_simp [hnR]
  let gap : ℤ := (v.val : ℤ) - w.val - k * n
  have hGap : (gap : ℝ) = t - s := by
    dsimp [gap]
    push_cast
    linarith only [hkN]
  have hs' := abs_le.mp hs
  have ht' := abs_le.mp ht
  have hGapLo : (-1 : ℤ) < gap := by
    exact_mod_cast (show (-1 : ℝ) < gap by linarith [hGap, hs'.2, ht'.1])
  have hGapHi : gap < (1 : ℤ) := by
    exact_mod_cast (show (gap : ℝ) < 1 by linarith [hGap, hs'.1, ht'.2])
  have hZero : gap = 0 := by omega
  have hShift : (v.val : ℤ) - w.val = k * n := sub_eq_zero.mp hZero
  have hMod : Nat.ModEq n v.val w.val := Nat.modEq_iff_dvd.mpr ⟨-k, by
    rw [mul_neg, mul_comm (n : ℤ) k, ← hShift, neg_sub]⟩
  have hVW : v.val % n = w.val % n := hMod
  rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at hVW
  have hZeroR : (gap : ℝ) = 0 := by exact_mod_cast hZero
  exact ⟨Fin.ext hVW, by linarith [hGap, hZeroR]⟩

/-- The actual corner patch uses an angular offset of at most one-quarter
of a side and radial depth at most one-quarter of the carrier radius. -/
def cornerSectorPoint (p b : ℕ) (v : Corner p b) (r t : unitInterval) :
    Complex.ClosedUnitDisc :=
  let depth := r.val / 4 * Real.sin (Real.pi * t.val)
  let angle := ((v.val : ℝ) - r.val / 4 * Real.cos (Real.pi * t.val)) /
    (orientableBoundaryWord p b).length
  ⟨(1 - depth : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal angle).val, by
    have hR : 0 ≤ r.val / 4 := div_nonneg r.property.1 (by norm_num)
    have hT : 0 ≤ Real.pi * t.val := mul_nonneg Real.pi_pos.le t.property.1
    have hTle : Real.pi * t.val ≤ Real.pi :=
      mul_le_of_le_one_right Real.pi_pos.le t.property.2
    have hD : 0 ≤ depth := mul_nonneg hR (Real.sin_nonneg_of_nonneg_of_le_pi hT hTle)
    have hDle : depth ≤ 1 :=
      (mul_le_of_le_one_right hR (Real.sin_le_one _)).trans (by linarith [r.property.2])
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hDle),
      unitBoundaryPoint_norm, mul_one]
    exact sub_le_self 1 hD⟩

theorem continuous_cornerSectorPoint (p b : ℕ) (v : Corner p b) :
    Continuous (fun c : unitInterval × unitInterval => cornerSectorPoint p b v c.1 c.2) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  let radius (c : unitInterval × unitInterval) : ℝ := 1 - c.1.val / 4 * Real.sin (Real.pi * c.2.val)
  let angle (c : unitInterval × unitInterval) : ℝ :=
    ((v.val : ℝ) - c.1.val / 4 * Real.cos (Real.pi * c.2.val)) / (orientableBoundaryWord p b).length
  have hRadius : Continuous radius := by
    dsimp [radius]
    fun_prop
  have hAngle : Continuous angle := by
    dsimp [angle]
    fun_prop
  change Continuous (fun c => radius c • (Complex.ClosedUnitDisc.bdyPtOfReal (angle c)).val)
  exact hRadius.smul (continuous_unitBoundaryPoint_val.comp hAngle)

theorem cornerSectorPoint_norm (p b : ℕ) (v : Corner p b) (r t : unitInterval) :
    ‖(cornerSectorPoint p b v r t).val‖ = 1 - r.val / 4 * Real.sin (Real.pi * t.val) := by
  let depth := r.val / 4 * Real.sin (Real.pi * t.val)
  let angle := ((v.val : ℝ) - r.val / 4 * Real.cos (Real.pi * t.val)) /
    (orientableBoundaryWord p b).length
  have hR : 0 ≤ r.val / 4 := div_nonneg r.property.1 (by norm_num)
  have hD : depth ≤ 1 :=
    (mul_le_of_le_one_right hR (Real.sin_le_one _)).trans (by linarith [r.property.2])
  change ‖(1 - depth : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal angle).val‖ = 1 - depth
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hD), unitBoundaryPoint_norm, mul_one]

/-- Every non-tip point between the incoming and outgoing rays lies
strictly inside the original disk, where no boundary gluing applies. -/
theorem cornerSectorPoint_on_original_boundary (p b : ℕ) (v : Corner p b)
    (r t : unitInterval) : ‖(cornerSectorPoint p b v r t).val‖ = 1 ↔
      r = 0 ∨ t = 0 ∨ t = 1 := by
  rw [cornerSectorPoint_norm]
  constructor
  · intro h
    have hZero : r.val / 4 * Real.sin (Real.pi * t.val) = 0 := by linarith
    rcases mul_eq_zero.mp hZero with hR | hS
    · left
      apply Subtype.ext
      have hR' : r.val = 0 := by linarith
      simpa only [interval_zero_val] using hR'
    · right
      by_cases hT₀ : t = 0
      · exact Or.inl hT₀
      by_cases hT₁ : t = 1
      · exact Or.inr hT₁
      have hT0' : t.val ≠ 0 := fun hEq => hT₀ (Subtype.ext hEq)
      have hT1' : t.val ≠ 1 := fun hEq => hT₁ (Subtype.ext hEq)
      have hLo : 0 < Real.pi * t.val := mul_pos Real.pi_pos
        (lt_of_le_of_ne t.property.1 hT0'.symm)
      have hHi : Real.pi * t.val < Real.pi := mul_lt_of_lt_one_right Real.pi_pos
        (lt_of_le_of_ne t.property.2 hT1')
      exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hLo hHi).ne' hS)
  · rintro (rfl | rfl | rfl) <;> simp

def sectorOffset (r : unitInterval) : unitInterval :=
  ⟨r.val / 4, div_nonneg r.property.1 (by norm_num), by linarith [r.property.2]⟩

@[simp] theorem cornerSectorPoint_tip (p b : ℕ) (v : Corner p b) (t : unitInterval) :
    cornerSectorPoint p b v 0 t = (matching p b).arc v 0 := by
  apply Subtype.ext
  simp [cornerSectorPoint, FiniteSideMatching.arc]

/-- Before the original quotient, the narrow corner sectors are disjoint.
Each non-tip point has unique radial and angular parameters. -/
theorem cornerSectorPoint_raw_fiber (p b : ℕ) (v w : Corner p b) (r s t u : unitInterval) :
    cornerSectorPoint p b v r t = cornerSectorPoint p b w s u ↔
      v = w ∧ r = s ∧ (r = 0 ∨ t = u) := by
  constructor
  · intro h
    let d := r.val / 4 * Real.sin (Real.pi * t.val)
    let e := s.val / 4 * Real.sin (Real.pi * u.val)
    let x := -(r.val / 4 * Real.cos (Real.pi * t.val))
    let y := -(s.val / 4 * Real.cos (Real.pi * u.val))
    let n := (orientableBoundaryWord p b).length
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le v.val) v.isLt
    have hr : 0 ≤ r.val / 4 := div_nonneg r.property.1 (by norm_num)
    have hs : 0 ≤ s.val / 4 := div_nonneg s.property.1 (by norm_num)
    have hdSmall : d < 1 :=
      (mul_le_of_le_one_right hr (Real.sin_le_one _)).trans_lt (by linarith [r.property.2])
    have hNorm := congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) h
    rw [cornerSectorPoint_norm, cornerSectorPoint_norm] at hNorm
    change 1 - d = 1 - e at hNorm
    have hDepth : d = e := by linarith only [hNorm]
    have hValue := congrArg Subtype.val h
    have huv : (1 - d : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + x) / n)).val =
        (1 - e : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal (((w.val : ℝ) + y) / n)).val := by
      simpa only [cornerSectorPoint, d, e, x, y, n, sub_eq_add_neg] using hValue
    rw [← hDepth] at huv
    have hBoundary : Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + x) / n) =
        Complex.ClosedUnitDisc.bdyPtOfReal (((w.val : ℝ) + y) / n) :=
      Subtype.ext (smul_right_injective ℂ (sub_pos.mpr hdSmall).ne' huv)
    have hx : |x| ≤ 1 / 4 := by
      rw [show x = -(r.val / 4 * Real.cos (Real.pi * t.val)) from rfl, abs_neg, abs_mul,
        abs_of_nonneg hr]
      exact (mul_le_of_le_one_right hr (Real.abs_cos_le_one _)).trans (by linarith [r.property.2])
    have hy : |y| ≤ 1 / 4 := by
      rw [show y = -(s.val / 4 * Real.cos (Real.pi * u.val)) from rfl, abs_neg, abs_mul,
        abs_of_nonneg hs]
      exact (mul_le_of_le_one_right hs (Real.abs_cos_le_one _)).trans (by linarith [s.property.2])
    obtain ⟨hCorner, hTangent⟩ := quarterAngle_injective hn v w hx hy hBoundary
    have hSquares (a c : unitInterval) :
        (a.val / 4 * Real.sin (Real.pi * c.val)) ^ 2 +
          (-(a.val / 4 * Real.cos (Real.pi * c.val))) ^ 2 = (a.val / 4) ^ 2 := by
      calc
        _ = (a.val / 4) ^ 2 * (Real.sin (Real.pi * c.val) ^ 2 + Real.cos (Real.pi * c.val) ^ 2) := by
          ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hSquare : (r.val / 4) ^ 2 = (s.val / 4) ^ 2 := by
      rw [← hSquares r t, ← hSquares s u]
      change d ^ 2 + x ^ 2 = e ^ 2 + y ^ 2
      rw [hDepth, hTangent]
    have hRadial : r = s := by
      apply Subtype.ext
      have hprod : (r.val - s.val) * (r.val + s.val) = 0 := by nlinarith only [hSquare]
      rcases mul_eq_zero.mp hprod with hDiff | hSum
      · exact sub_eq_zero.mp hDiff
      · linarith [r.property.1, s.property.1]
    refine ⟨hCorner, hRadial, ?_⟩
    by_cases h0 : r = 0
    · exact Or.inl h0
    · right
      have hCos : r.val / 4 * Real.cos (Real.pi * t.val) =
          s.val / 4 * Real.cos (Real.pi * u.val) := neg_inj.mp hTangent
      rw [← hRadial] at hCos
      have hr0 : r.val / 4 ≠ 0 := div_ne_zero (fun he => h0 (Subtype.ext he)) (by norm_num)
      have hAngle (a : unitInterval) : Real.pi * a.val ∈ Icc 0 Real.pi :=
        ⟨mul_nonneg Real.pi_pos.le a.property.1, mul_le_of_le_one_right Real.pi_pos.le a.property.2⟩
      have hEq := Real.strictAntiOn_cos.injOn (hAngle t) (hAngle u)
        (mul_left_cancel₀ hr0 hCos)
      exact Subtype.ext (mul_left_cancel₀ Real.pi_pos.ne' hEq)
  · rintro ⟨rfl, rfl, h⟩
    rcases h with rfl | rfl
    · rw [cornerSectorPoint_tip, cornerSectorPoint_tip]
    · rfl

theorem cornerSectorPoint_outgoing (p b : ℕ) (v : Corner p b) (r : unitInterval) :
    cornerSectorPoint p b v r 1 = (matching p b).arc v (sectorOffset r) := by
  apply Subtype.ext
  simp [cornerSectorPoint, sectorOffset, FiniteSideMatching.arc, sub_neg_eq_add]

theorem cornerSectorPoint_incoming (p b : ℕ) (v : Corner p b) (r : unitInterval) :
    cornerSectorPoint p b (next v) r 0 =
      (matching p b).arc v (unitInterval.symm (sectorOffset r)) := by
  have hv := v.isLt
  let n := (orientableBoundaryWord p b).length
  have hn : 0 < n := by dsimp [n]; omega
  change v.val < n at hv
  have hIncoming : cornerSectorPoint p b (next v) r 0 =
      Complex.ClosedUnitDisc.bdyPtOfReal ((((next v).val : ℝ) - r.val / 4) / n) := by
    apply Subtype.ext
    simp [cornerSectorPoint, n]
  rw [hIncoming]
  change Complex.ClosedUnitDisc.bdyPtOfReal ((((next v).val : ℝ) - r.val / 4) / n) =
    Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + (1 - r.val / 4)) / n)
  by_cases h : v.val + 1 < n
  · have hnext : (next v).val = v.val + 1 := Nat.mod_eq_of_lt h
    rw [hnext, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have hLast : v.val + 1 = n := by omega
    have hnext : (next v).val = 0 := by
      change (v.val + 1) % n = 0
      rw [hLast, Nat.mod_self]
    rw [hnext, Nat.cast_zero]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hLastR : (v.val : ℝ) + 1 = n := by exact_mod_cast hLast
    rw [show ((v.val : ℝ) + (1 - r.val / 4)) / n = (0 - r.val / 4) / n + 1 from by
      field_simp [hnR]
      linarith only [hLastR]]
    exact (unitBoundaryPoint_add_one _).symm

/-- The sector's outgoing ray is identified with the next sector's incoming
ray using the original side relation, with the same radial parameter. -/
theorem cornerSectorPoint_paired (p b : ℕ) (v : Corner p b)
    (hv : mate p b v ≠ v) (r : unitInterval) :
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r 1) =
      Quot.mk (OrientableRel p b) (cornerSectorPoint p b (next (mate p b v)) r 0) := by
  rw [cornerSectorPoint_outgoing, cornerSectorPoint_incoming]
  have h : Quot.mk (matching p b).relation ((matching p b).arc v (sectorOffset r)) =
      Quot.mk (matching p b).relation
        ((matching p b).arc (mate p b v) (unitInterval.symm (sectorOffset r))) :=
    Quot.sound ⟨v, hv, sectorOffset r, rfl, rfl⟩
  simpa only [matchingBenchmarkHomeomorph_mk] using congrArg (matchingBenchmarkHomeomorph p b) h

/-- The target sectors of the closed link divide a whole disk into
`4 * p + b` equal angular sectors. -/
def closedSectorCoordinate (p b : ℕ) (v : Corner p b) (r t : unitInterval) : ℂ :=
  (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal
    (((closedLinkRank p b v : ℝ) + t.val) / ((4 * p + b : ℕ) : ℝ))).val

theorem continuous_closedSectorCoordinate (p b : ℕ) (v : Corner p b) :
    Continuous (fun c : unitInterval × unitInterval => closedSectorCoordinate p b v c.1 c.2) := by
  have hR : Continuous (fun c : unitInterval × unitInterval => c.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun c : unitInterval × unitInterval =>
      ((closedLinkRank p b v : ℝ) + c.2.val) / ((4 * p + b : ℕ) : ℝ)) := by
    fun_prop
  exact hR.smul (continuous_unitBoundaryPoint_val.comp hA)

theorem closedSectorCoordinate_paired (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (hv : label p b v = none) (r : unitInterval) :
    closedSectorCoordinate p b v r 1 = closedSectorCoordinate p b (next (mate p b v)) r 0 := by
  let m := 4 * p + b
  let j := closedLinkRank p b v
  have hj : j < m := closedLinkRank_lt p b v
  have hm : 0 < m := by rcases hvalid with h | h <;> dsimp [m] <;> omega
  have hNext : closedLinkRank p b (next (mate p b v)) = (j + 1) % m :=
    (closedLink_next_mate p b hvalid v hv).2
  unfold closedSectorCoordinate
  simp only [interval_one_val, interval_zero_val, add_zero, hNext]
  change (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal (((j : ℝ) + 1) / m)).val =
    (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal ((((j + 1) % m : ℕ) : ℝ) / m)).val
  by_cases h : j + 1 < m
  · simp [Nat.mod_eq_of_lt h]
  · have hLast : j + 1 = m := by omega
    have hLastR : (j : ℝ) + 1 = m := by exact_mod_cast hLast
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [hLast, Nat.mod_self, Nat.cast_zero, zero_div, hLastR, div_self hmR]
    simpa only [zero_add] using congrArg (fun z : Complex.ClosedUnitDisc => (r.val : ℝ) • z.val)
      (unitBoundaryPoint_add_one 0)

/-- The target sectors of each boundary link are the two quarters of a
closed upper half disk, in the order `B j 2`, `B j 1`. -/
def boundarySectorCoordinate (i : Fin 2) (r t : unitInterval) : ℂ :=
  (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal (((i.val : ℝ) + t.val) / 4)).val

theorem continuous_boundarySectorCoordinate (i : Fin 2) :
    Continuous (fun c : unitInterval × unitInterval => boundarySectorCoordinate i c.1 c.2) := by
  have hR : Continuous (fun c : unitInterval × unitInterval => c.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hA : Continuous (fun c : unitInterval × unitInterval => ((i.val : ℝ) + c.2.val) / 4) := by
    fun_prop
  exact hR.smul (continuous_unitBoundaryPoint_val.comp hA)

theorem boundarySectorCoordinate_paired (r : unitInterval) :
    boundarySectorCoordinate 0 r 1 = boundarySectorCoordinate 1 r 0 := by
  norm_num [boundarySectorCoordinate, interval_zero_val, interval_one_val]

end WP.Topology.CanonicalOrientableBoundary


/-! Descend a sector coordinate through its compact parametrization. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology

namespace WP.Topology.CanonicalOrientableBoundary

/-- Two compact parametrizations with exactly the same fibers identify
their actual image subspaces. -/
theorem exists_compactParametrizationHomeomorph
    {P X Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    (f : C(P, X)) (g : C(P, Y)) (hFiber : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : range f ≃ₜ range g, ∀ a, (e ⟨f a, mem_range_self a⟩).val = g a := by
  let F (a : P) : range f := ⟨f a, mem_range_self a⟩
  let G (a : P) : range g := ⟨g a, mem_range_self a⟩
  have hF : Surjective F := by
    rintro ⟨x, a, rfl⟩
    exact ⟨a, rfl⟩
  have hFc : Continuous F := f.continuous.subtype_mk _
  have hGc : Continuous G := g.continuous.subtype_mk _
  let map (x : range f) : range g := G x.property.choose
  have hMap (a : P) : map (F a) = G a := by
    apply Subtype.ext
    exact (hFiber _ _).mp (F a).property.choose_spec
  have hClosedF : IsClosedMap F := fun s hs => (hs.isCompact.image hFc).isClosed
  have hContinuous : Continuous map := (hClosedF.isQuotientMap hFc hF).continuous_iff.mpr (by
    have hComp : map ∘ F = G := funext hMap
    rw [hComp]
    exact hGc)
  have hBijective : Bijective map := by
    constructor
    · intro x y he
      obtain ⟨a, rfl⟩ := hF x
      obtain ⟨b, rfl⟩ := hF y
      rw [hMap, hMap] at he
      exact Subtype.ext ((hFiber a b).mpr (congrArg Subtype.val he))
    · rintro ⟨y, a, rfl⟩
      exact ⟨F a, hMap a⟩
  let : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range f.continuous)
  let e := Equiv.ofBijective map hBijective
  have hClosedE : IsClosedMap e := fun s hs => (hs.isCompact.image hContinuous).isClosed
  exact ⟨e.toHomeomorphOfContinuousClosed hContinuous hClosedE,
    fun a => congrArg Subtype.val (hMap a)⟩

end WP.Topology.CanonicalOrientableBoundary


/-! Radial strips on the original sides of the stock disk quotient. -/

noncomputable section
set_option autoImplicit false

open Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

private theorem unitArc_norm (p b : ℕ) (v : Corner p b) (s : unitInterval) :
    ‖((matching p b).arc v s).val‖ = 1 := by
  change ‖(Complex.ClosedUnitDisc.bdyPtOfReal
    (((v.val : ℝ) + s.val) / (orientableBoundaryWord p b).length)).val‖ = 1
  exact mem_sphere_zero_iff_norm.mp
    (((v.val : ℝ) + s.val) / (orientableBoundaryWord p b).length).fourierChar.2

/-- An inward radial strip follows the original side parameter exactly.
The depth uses at most one-quarter of the radius. -/
def sideCollarPoint (p b : ℕ) (v : Corner p b) (s d : unitInterval) : Complex.ClosedUnitDisc :=
  ⟨(1 - d.val / 4 : ℝ) • ((matching p b).arc v s).val, by
    have h : 0 ≤ 1 - d.val / 4 := by linarith [d.property.2]
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h, unitArc_norm, mul_one]
    exact sub_le_self _ (div_nonneg d.property.1 (by norm_num))⟩

theorem continuous_sideCollarPoint (p b : ℕ) (v : Corner p b) :
    Continuous (fun q : unitInterval × unitInterval => sideCollarPoint p b v q.1 q.2) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  have hR : Continuous (fun q : unitInterval × unitInterval => (1 - q.2.val / 4 : ℝ)) := by fun_prop
  have hAngle : Continuous (fun q : unitInterval × unitInterval => ((matching p b).arc v q.1).val) :=
    continuous_subtype_val.comp ((UniformMatching.continuous_arc (matching p b) v).comp continuous_fst)
  exact hR.smul hAngle

theorem sideCollarPoint_norm (p b : ℕ) (v : Corner p b) (s d : unitInterval) :
    ‖(sideCollarPoint p b v s d).val‖ = 1 - d.val / 4 := by
  have h : 0 ≤ 1 - d.val / 4 := by linarith [d.property.2]
  change ‖(1 - d.val / 4 : ℝ) • ((matching p b).arc v s).val‖ = 1 - d.val / 4
  rw [norm_smul, Real.norm_of_nonneg h, unitArc_norm, mul_one]

@[simp] theorem sideCollarPoint_zero (p b : ℕ) (v : Corner p b) (s : unitInterval) :
    sideCollarPoint p b v s 0 = (matching p b).arc v s := by
  apply Subtype.ext
  simp [sideCollarPoint]

/-- The two radial strips meet precisely at their original paired edge,
with its prescribed reversed angular parameter. -/
theorem sideCollarPoint_seam (p b : ℕ) (v : Corner p b) (hv : mate p b v ≠ v)
    (s : unitInterval) :
    Quot.mk (OrientableRel p b) (sideCollarPoint p b v s 0) =
      Quot.mk (OrientableRel p b) (sideCollarPoint p b (mate p b v) (unitInterval.symm s) 0) := by
  simp only [sideCollarPoint_zero]
  have h : Quot.mk (matching p b).relation ((matching p b).arc v s) =
      Quot.mk (matching p b).relation ((matching p b).arc (mate p b v) (unitInterval.symm s)) :=
    Quot.sound ⟨v, hv, s, rfl, rfl⟩
  simpa only [matchingBenchmarkHomeomorph_mk] using congrArg (matchingBenchmarkHomeomorph p b) h

end WP.Topology.CanonicalOrientableBoundary


/-! Exact fibers of the sector parametrization after the original stock
boundary identifications. -/

noncomputable section
set_option autoImplicit false

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification
open UniformMatching

/-- The actual outgoing ray of `v` meets the actual incoming ray of `w`. -/
def CornerSectorSeam (p b : ℕ) (v w : Corner p b) (t u : unitInterval) : Prop :=
  t = 1 ∧ u = 0 ∧ mate p b v ≠ v ∧ w = next (mate p b v)

private theorem sectorOffset_injective : Function.Injective sectorOffset := by
  intro r s h
  have he := congrArg Subtype.val h
  change r.val / 4 = s.val / 4 at he
  exact Subtype.ext (by linarith only [he])

private theorem sectorOffset_ne_mirror (r s : unitInterval) :
    sectorOffset r ≠ unitInterval.symm (sectorOffset s) := by
  intro h
  have he := congrArg Subtype.val h
  change r.val / 4 = 1 - s.val / 4 at he
  linarith [r.property.2, s.property.2]

private theorem interior_arc_eq {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    {i j : Fin n} {s t : unitInterval} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h : M.arc i s = M.arc j t) : i = j ∧ s = t := by
  rcases (arc_eq_iff M hn i j s t).mp h with he | ⟨he, _, _⟩ | ⟨he, _, _⟩
  · exact he
  · exact False.elim (h1 he)
  · exact False.elim (h0 he)

theorem cornerSectorPoint_original_ray (p b : ℕ) (v : Corner p b)
    (r t : unitInterval) (hr : r ≠ 0) (h : ‖(cornerSectorPoint p b v r t).val‖ = 1) :
    ∃ (i : Corner p b) (a : unitInterval),
      cornerSectorPoint p b v r t = (matching p b).arc i a ∧ a ≠ 0 ∧ a ≠ 1 ∧
        ((t = 1 ∧ i = v ∧ a = sectorOffset r) ∨
          (t = 0 ∧ next i = v ∧ a = unitInterval.symm (sectorOffset r))) := by
  have hOff₀ : sectorOffset r ≠ 0 := by
    intro he
    have he' := congrArg Subtype.val he
    change r.val / 4 = 0 at he'
    apply hr
    apply Subtype.ext
    change r.val = 0
    linarith only [he']
  have hOff₁ : sectorOffset r ≠ 1 := by
    intro he
    have he' := congrArg Subtype.val he
    change r.val / 4 = 1 at he'
    linarith [r.property.2]
  rcases ((cornerSectorPoint_on_original_boundary p b v r t).mp h).resolve_left hr with rfl | rfl
  · let i := (finRotate (orientableBoundaryWord p b).length).symm v
    have hi : next i = v := by
      rw [next_eq_finRotate]
      exact (finRotate _).apply_symm_apply v
    have hA₀ : unitInterval.symm (sectorOffset r) ≠ 0 := by
      intro he
      apply hOff₁
      simpa only [unitInterval.symm_symm, unitInterval.symm_zero] using congrArg unitInterval.symm he
    have hA₁ : unitInterval.symm (sectorOffset r) ≠ 1 := by
      intro he
      apply hOff₀
      simpa only [unitInterval.symm_symm, unitInterval.symm_one] using congrArg unitInterval.symm he
    exact ⟨i, _, hi ▸ cornerSectorPoint_incoming p b i r, hA₀, hA₁,
      Or.inr ⟨rfl, hi, rfl⟩⟩
  · exact ⟨v, sectorOffset r, cornerSectorPoint_outgoing p b v r, hOff₀, hOff₁,
      Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- The exact quotient parameter fibers are literal equality within a
sector, the prescribed radial seams, or original corner equivalence at
the tips. -/
theorem cornerSectorPoint_quotient_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) (r s t u : unitInterval) :
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) =
        Quot.mk (OrientableRel p b) (cornerSectorPoint p b w s u) ↔
      (v = w ∧ r = s ∧ (r = 0 ∨ t = u)) ∨
      (r = s ∧ (CornerSectorSeam p b v w t u ∨ CornerSectorSeam p b w v u t)) ∨
      (r = 0 ∧ s = 0 ∧ label p b v = label p b w) := by
  let M := matching p b
  let L := cornerSectorPoint p b v r t
  let R := cornerSectorPoint p b w s u
  have hn := word_pos p b hvalid
  constructor
  · intro hQ
    have hQm : Quot.mk M.relation L = Quot.mk M.relation R :=
      (matchingBenchmarkHomeomorph p b).injective (by
        simpa only [M, L, R, matchingBenchmarkHomeomorph_mk] using hQ)
    have hNormal := (eqvGen_iff_normal M hn L R).mp (Quot.eqvGen_exact hQm)
    have hCorner : CornerPair M L R → r = 0 ∧ s = 0 ∧ label p b v = label p b w := by
      rintro ⟨i, j, _, hi, hj⟩
      have hr : r = 0 := ((cornerSectorPoint_raw_fiber p b v i r 0 t 0).mp
        (hi.trans (cornerSectorPoint_tip p b i 0).symm)).2.1
      have hs : s = 0 := ((cornerSectorPoint_raw_fiber p b w j s 0 u 0).mp
        (hj.trans (cornerSectorPoint_tip p b j 0).symm)).2.1
      exact ⟨hr, hs, (cornerPoint_eq_iff p b hvalid v w).mp (by
        simpa only [hr, hs, cornerSectorPoint_tip, cornerPoint] using hQ)⟩
    rcases hNormal with hRaw | hRel | hPair
    · exact Or.inl ((cornerSectorPoint_raw_fiber p b v w r s t u).mp hRaw)
    · by_cases hr : r = 0
      · exact Or.inr (Or.inr (hCorner (relation_at_vertex M hn hRel ⟨v, by simp [L, hr, M]⟩)))
      by_cases hs : s = 0
      · exact Or.inr (Or.inr (hCorner (CornerPair.symm M
          (relation_at_vertex M hn (relation_symm M hRel) ⟨w, by simp [R, hs, M]⟩))))
      obtain ⟨z, hz, c, hzL, hzR⟩ := hRel
      have hNormArc (i : Corner p b) (a : unitInterval) : ‖(M.arc i a).val‖ = 1 := by
        simpa [M] using sideCollarPoint_norm p b i a 0
      have hBL : ‖L.val‖ = 1 := by rw [hzL]; exact hNormArc z c
      have hBR : ‖R.val‖ = 1 := by rw [hzR]; exact hNormArc (M.mate z) (unitInterval.symm c)
      obtain ⟨i, a, hL, ha₀, ha₁, hRayL⟩ := cornerSectorPoint_original_ray p b v r t hr hBL
      obtain ⟨j, b₀, hR, hb₀, hb₁, hRayR⟩ := cornerSectorPoint_original_ray p b w s u hs hBR
      obtain ⟨hi, ha⟩ := interior_arc_eq M hn ha₀ ha₁ (hL.symm.trans hzL)
      obtain ⟨hj, hb⟩ := interior_arc_eq M hn hb₀ hb₁ (hR.symm.trans hzR)
      have hMate : j = mate p b i := by rw [hi]; exact hj
      have hNe : mate p b i ≠ i := by rw [hi]; exact hz
      have hAngle : b₀ = unitInterval.symm a := by rw [ha]; exact hb
      rcases hRayL with ⟨ht, hi, ha⟩ | ⟨ht, hi, ha⟩
      · rcases hRayR with ⟨hu, _, hb⟩ | ⟨hu, hj, hb⟩
        · exact False.elim (sectorOffset_ne_mirror s r (by simpa only [ha, hb] using hAngle))
        · have he : unitInterval.symm (sectorOffset s) = unitInterval.symm (sectorOffset r) :=
            by simpa only [ha, hb] using hAngle
          have hRad : s = r := sectorOffset_injective (by
            simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm he)
          have hw : w = next (mate p b v) := by rw [← hj, hMate, hi]
          have hPair : mate p b v ≠ v := by rw [← hi]; exact hNe
          exact Or.inr (Or.inl ⟨hRad.symm, Or.inl ⟨ht, hu, hPair, hw⟩⟩)
      · rcases hRayR with ⟨hu, hj, hb⟩ | ⟨hu, _, hb⟩
        · have he : sectorOffset s = sectorOffset r := by
            simpa only [ha, hb, unitInterval.symm_symm] using hAngle
          have hw : w = mate p b i := hj.symm.trans hMate
          have hi' : mate p b w = i := by rw [hw, mate_involutive]
          have hv : v = next (mate p b w) := by rw [hi']; exact hi.symm
          have hwNe : mate p b w ≠ w := by rw [hi', hw]; exact Ne.symm hNe
          exact Or.inr (Or.inl ⟨(sectorOffset_injective he).symm, Or.inr ⟨hu, ht, hwNe, hv⟩⟩)
        · have he : unitInterval.symm (sectorOffset s) = sectorOffset r := by
            simpa only [ha, hb, unitInterval.symm_symm] using hAngle
          exact False.elim (sectorOffset_ne_mirror r s he.symm)
    · exact Or.inr (Or.inr (hCorner hPair))
  · rintro (hRaw | ⟨rfl, hSeam | hSeam⟩ | ⟨rfl, rfl, hLabel⟩)
    · exact congrArg (Quot.mk (OrientableRel p b)) ((cornerSectorPoint_raw_fiber p b v w r s t u).mpr hRaw)
    · obtain ⟨rfl, rfl, hv, rfl⟩ := hSeam
      exact cornerSectorPoint_paired p b v hv r
    · obtain ⟨rfl, rfl, hw, rfl⟩ := hSeam
      exact (cornerSectorPoint_paired p b w hw r).symm
    · simpa only [cornerSectorPoint_tip, cornerPoint] using (cornerPoint_eq_iff p b hvalid v w).mpr hLabel

end WP.Topology.CanonicalOrientableBoundary


/-! Compare the original quotient fibers with the angular fibers of
the disk at a closed vertex. -/

noncomputable section
set_option autoImplicit false

open Metric

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.PartialMatchingClassification
open UniformMatching

private theorem scaled_arc_eq {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    (i j : Fin n) (r s t u : unitInterval) :
    (r.val : ℝ) • (M.arc i t).val = (s.val : ℝ) • (M.arc j u).val ↔
      r = s ∧ (r = 0 ∨ ArcFiber i t j u) := by
  have hNorm (k : Fin n) (a : unitInterval) : ‖(M.arc k a).val‖ = 1 := by
    change ‖(Complex.ClosedUnitDisc.bdyPtOfReal (((k.val : ℝ) + a.val) / n)).val‖ = 1
    exact mem_sphere_zero_iff_norm.mp (((k.val : ℝ) + a.val) / n).fourierChar.2
  constructor
  · intro h
    have hnEq := congrArg (fun z : ℂ => ‖z‖) h
    rw [norm_smul, norm_smul, Real.norm_of_nonneg r.property.1,
      Real.norm_of_nonneg s.property.1, hNorm, hNorm, mul_one, mul_one] at hnEq
    have hR : r = s := Subtype.ext hnEq
    refine ⟨hR, ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    · have hval : r.val ≠ 0 := fun he => hr (Subtype.ext he)
      rw [← hR] at h
      exact Or.inr ((arc_eq_iff M hn i j t u).mp
        (Subtype.ext (smul_right_injective ℂ hval h)))
  · rintro ⟨rfl, h | h⟩
    · subst r
      simp
    · rw [(arc_eq_iff M hn i j t u).mpr h]

private theorem closedLinkOrder_next_mate (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (hv : label p b v = none) :
    closedLinkOrder p b ⟨next (mate p b v), (closedLink_next_mate p b hvalid v hv).1⟩ =
      finRotate (4 * p + b) (closedLinkOrder p b ⟨v, hv⟩) := by
  let i := closedLinkOrder p b ⟨v, hv⟩
  apply Fin.ext
  change closedLinkRank p b (next (mate p b v)) = (finRotate (4 * p + b) i).val
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  exact (closedLink_next_mate p b hvalid v hv).2

private theorem closedLink_mate_ne (p b : ℕ) (v : Corner p b) (hv : label p b v = none) :
    mate p b v ≠ v := by
  intro h
  obtain ⟨j, rfl⟩ := (link_mate_fixed_iff p b v).mp h
  simp [label_B] at hv

/-- The normalized whole-disk sectors have exactly the original stock
quotient identifications at the closed vertex. -/
theorem closedSectorCoordinate_exact_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) (hv : label p b v = none) (hw : label p b w = none)
    (r s t u : unitInterval) :
    closedSectorCoordinate p b v r t = closedSectorCoordinate p b w s u ↔
      Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) =
        Quot.mk (OrientableRel p b) (cornerSectorPoint p b w s u) := by
  let n := 4 * p + b
  have hn : 0 < n := by rcases hvalid with h | h <;> dsimp [n] <;> omega
  let M : FiniteSideMatching n := ⟨Equiv.refl _, fun _ => rfl⟩
  let i := closedLinkOrder p b ⟨v, hv⟩
  let j := closedLinkOrder p b ⟨w, hw⟩
  rw [cornerSectorPoint_quotient_fiber p b hvalid]
  constructor
  · intro h
    obtain ⟨hRad, hTip | hArc⟩ := (scaled_arc_eq M hn i j r s t u).mp h
    · exact Or.inr (Or.inr ⟨hTip, hRad.symm.trans hTip, hv.trans hw.symm⟩)
    · rcases hArc with ⟨hij, htu⟩ | ⟨ht, hu, hNext⟩ | ⟨ht, hu, hNext⟩
      · have he : v = w := congrArg Subtype.val ((closedLinkOrder p b).injective hij)
        exact Or.inl ⟨he, hRad, Or.inr htu⟩
      · have he : w = next (mate p b v) := congrArg Subtype.val ((closedLinkOrder p b).injective
          (hNext.symm.trans (closedLinkOrder_next_mate p b hvalid v hv).symm))
        exact Or.inr (Or.inl ⟨hRad, Or.inl ⟨ht, hu, closedLink_mate_ne p b v hv, he⟩⟩)
      · have he : v = next (mate p b w) := congrArg Subtype.val ((closedLinkOrder p b).injective
          (hNext.symm.trans (closedLinkOrder_next_mate p b hvalid w hw).symm))
        exact Or.inr (Or.inl ⟨hRad, Or.inr ⟨hu, ht, closedLink_mate_ne p b w hw, he⟩⟩)
  · rintro (⟨rfl, rfl, h | h⟩ | ⟨rfl, hSeam | hSeam⟩ | ⟨rfl, rfl, _⟩)
    · subst r
      simp [closedSectorCoordinate]
    · subst u
      rfl
    · obtain ⟨rfl, rfl, _, rfl⟩ := hSeam
      exact closedSectorCoordinate_paired p b hvalid v hv r
    · obtain ⟨rfl, rfl, _, rfl⟩ := hSeam
      exact (closedSectorCoordinate_paired p b hvalid w hw r).symm
    · simp [closedSectorCoordinate]

/-- The first sector is the incoming-free corner and the second is the
outgoing-free corner of the same literal boundary vertex. -/
def boundarySectorCorner (p b : ℕ) (j : Fin b) (i : Fin 2) : Corner p b :=
  if i = 0 then B p b j 2 else B p b j 1

private theorem boundaryCorners_ne (p b : ℕ) (j : Fin b) : B p b j 1 ≠ B p b j 2 := by
  intro h
  have he := congrArg Fin.val h
  change 4 * p + j.val * 3 + 1 = 4 * p + j.val * 3 + 2 at he
  omega

private theorem boundarySectorCorner_injective (p b : ℕ) (j : Fin b) :
    Function.Injective (boundarySectorCorner p b j) := by
  intro i k h
  fin_cases i <;> fin_cases k <;>
    simp_all [boundarySectorCorner, boundaryCorners_ne p b j, (boundaryCorners_ne p b j).symm]

private theorem boundarySectorCorner_label (p b : ℕ) (j : Fin b) (i : Fin 2) :
    label p b (boundarySectorCorner p b j i) = some j := by
  fin_cases i <;> simp [boundarySectorCorner, label_B]

private theorem boundarySectorCorner_seam (p b : ℕ) (j : Fin b) (i k : Fin 2)
    (t u : unitInterval) :
    CornerSectorSeam p b (boundarySectorCorner p b j i) (boundarySectorCorner p b j k) t u ↔
      i = 0 ∧ k = 1 ∧ t = 1 ∧ u = 0 := by
  obtain ⟨hFree, _, hNe, hStep⟩ := boundaryLink_seams p b j
  fin_cases i <;> fin_cases k <;>
    simp [boundarySectorCorner, CornerSectorSeam, hFree, hNe, hStep,
      (boundaryCorners_ne p b j).symm]

private theorem boundarySector_arc_step {i k : Fin 2}
    (h : finRotate 4 (Fin.castLE (by decide : 2 ≤ 4) i) = Fin.castLE (by decide : 2 ≤ 4) k) :
    i = 0 ∧ k = 1 := by
  have hi := i.isLt
  have hk := k.isLt
  have he := congrArg Fin.val h
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod] at he
  change (i.val + 1) % 4 = k.val at he
  rw [Nat.mod_eq_of_lt (by omega)] at he
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- The normalized upper half-disk has exactly the original quotient
identifications at the free-boundary vertex. -/
theorem boundarySectorCoordinate_exact_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) (i k : Fin 2) (r s t u : unitInterval) :
    boundarySectorCoordinate i r t = boundarySectorCoordinate k s u ↔
      Quot.mk (OrientableRel p b) (cornerSectorPoint p b (boundarySectorCorner p b j i) r t) =
        Quot.mk (OrientableRel p b) (cornerSectorPoint p b (boundarySectorCorner p b j k) s u) := by
  let M : FiniteSideMatching 4 := ⟨Equiv.refl _, fun _ => rfl⟩
  let i₄ := Fin.castLE (by decide : 2 ≤ 4) i
  let k₄ := Fin.castLE (by decide : 2 ≤ 4) k
  rw [cornerSectorPoint_quotient_fiber p b hvalid]
  constructor
  · intro h
    obtain ⟨hRad, hTip | hArc⟩ := (scaled_arc_eq M (by decide) i₄ k₄ r s t u).mp h
    · exact Or.inr (Or.inr ⟨hTip, hRad.symm.trans hTip,
        (boundarySectorCorner_label p b j i).trans (boundarySectorCorner_label p b j k).symm⟩)
    · rcases hArc with ⟨hIK, htu⟩ | ⟨ht, hu, hStep⟩ | ⟨ht, hu, hStep⟩
      · have he : i = k := Fin.ext (congrArg (fun x : Fin 4 => x.val) hIK)
        exact Or.inl ⟨congrArg (boundarySectorCorner p b j) he, hRad, Or.inr htu⟩
      · obtain ⟨hi, hk⟩ := boundarySector_arc_step hStep
        exact Or.inr (Or.inl ⟨hRad, Or.inl
          ((boundarySectorCorner_seam p b j i k t u).mpr ⟨hi, hk, ht, hu⟩)⟩)
      · obtain ⟨hk, hi⟩ := boundarySector_arc_step hStep
        exact Or.inr (Or.inl ⟨hRad, Or.inr
          ((boundarySectorCorner_seam p b j k i u t).mpr ⟨hk, hi, hu, ht⟩)⟩)
  · rintro (⟨hCorners, rfl, h | h⟩ | ⟨rfl, hSeam | hSeam⟩ | ⟨rfl, rfl, _⟩)
    · subst r
      simp [boundarySectorCoordinate]
    · have hi : i = k := boundarySectorCorner_injective p b j hCorners
      subst k
      subst u
      rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := (boundarySectorCorner_seam p b j i k t u).mp hSeam
      exact boundarySectorCoordinate_paired r
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := (boundarySectorCorner_seam p b j k i u t).mp hSeam
      exact (boundarySectorCoordinate_paired r).symm
    · simp [boundarySectorCoordinate]

end WP.Topology.CanonicalOrientableBoundary


/-! Compact local carrier homeomorphisms at the actual stock vertices. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces

abbrev ClosedVertexParameters (p b : ℕ) :=
  {v : Corner p b // label p b v = none} × (unitInterval × unitInterval)

abbrev BoundaryVertexParameters := Fin 2 × (unitInterval × unitInterval)

def closedVertexProjection (p b : ℕ) :
    C(ClosedVertexParameters p b, Quot (OrientableRel p b)) :=
  ⟨fun a => Quot.mk (OrientableRel p b) (cornerSectorPoint p b a.1.val a.2.1 a.2.2),
    continuous_prod_of_discrete_left.mpr fun v =>
      continuous_quot_mk.comp (continuous_cornerSectorPoint p b v.val)⟩

def closedVertexCoordinates (p b : ℕ) : C(ClosedVertexParameters p b, ℂ) :=
  ⟨fun a => closedSectorCoordinate p b a.1.val a.2.1 a.2.2,
    continuous_prod_of_discrete_left.mpr fun v => continuous_closedSectorCoordinate p b v.val⟩

def boundaryVertexProjection (p b : ℕ) (j : Fin b) :
    C(BoundaryVertexParameters, Quot (OrientableRel p b)) :=
  ⟨fun a => Quot.mk (OrientableRel p b)
      (cornerSectorPoint p b (boundarySectorCorner p b j a.1) a.2.1 a.2.2),
    continuous_prod_of_discrete_left.mpr fun i =>
      continuous_quot_mk.comp (continuous_cornerSectorPoint p b (boundarySectorCorner p b j i))⟩

def boundaryVertexCoordinates : C(BoundaryVertexParameters, ℂ) :=
  ⟨fun a => boundarySectorCoordinate a.1 a.2.1 a.2.2,
    continuous_prod_of_discrete_left.mpr continuous_boundarySectorCoordinate⟩

/-- The closed vertex's compact carrier has the exact continuous disk
coordinates on every sector. -/
theorem exists_closedVertex_compactSectorHomeomorph (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ∃ e : range (closedVertexProjection p b) ≃ₜ range (closedVertexCoordinates p b),
      ∀ a, (e ⟨closedVertexProjection p b a, mem_range_self a⟩).val = closedVertexCoordinates p b a := by
  let : T2Space (Quot (OrientableRel p b)) := orientable_quotient_t2 p b hvalid
  exact exists_compactParametrizationHomeomorph (closedVertexProjection p b) (closedVertexCoordinates p b)
    fun a c => (closedSectorCoordinate_exact_fiber p b hvalid a.1.val c.1.val a.1.property c.1.property
      a.2.1 c.2.1 a.2.2 c.2.2).symm

/-- Each free-boundary vertex's compact carrier has the prescribed
continuous half-disk sector coordinates. -/
theorem exists_boundaryVertex_compactSectorHomeomorph (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    ∃ e : range (boundaryVertexProjection p b j) ≃ₜ range boundaryVertexCoordinates,
      ∀ a, (e ⟨boundaryVertexProjection p b j a, mem_range_self a⟩).val = boundaryVertexCoordinates a := by
  let : T2Space (Quot (OrientableRel p b)) := orientable_quotient_t2 p b hvalid
  exact exists_compactParametrizationHomeomorph (boundaryVertexProjection p b j) boundaryVertexCoordinates
    fun a c => (boundarySectorCoordinate_exact_fiber p b hvalid j a.1 c.1 a.2.1 c.2.1 a.2.2 c.2.2).symm

end WP.Topology.CanonicalOrientableBoundary


/-! The exact target carriers of the closed-vertex and boundary-vertex
sector charts. -/

noncomputable section
set_option autoImplicit false

open Set Metric

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

private theorem stockUnitPoint_norm (θ : ℝ) : ‖(Complex.ClosedUnitDisc.bdyPtOfReal θ).val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.fourierChar.2

theorem stockUnitPoint_re (θ : ℝ) :
    (Complex.ClosedUnitDisc.bdyPtOfReal θ).val.re = Real.cos (2 * Real.pi * θ) := by
  change (Complex.exp ((↑(2 * Real.pi * θ) : ℂ) * Complex.I)).re = _
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem stockUnitPoint_im (θ : ℝ) :
    (Complex.ClosedUnitDisc.bdyPtOfReal θ).val.im = Real.sin (2 * Real.pi * θ) := by
  change (Complex.exp ((↑(2 * Real.pi * θ) : ℂ) * Complex.I)).im = _
  simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]

private theorem exists_stock_polar_angle (z : ℂ) :
    ∃ θ ∈ Ico (0 : ℝ) 1, z = (‖z‖ : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal θ).val := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩
  have hNorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let c : Circle := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hNorm])⟩
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)
  let a := e.symm c
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let normal := AddCircle.equivIco (1 : ℝ) 0
  let θ := normal a
  have hAngle : (θ.val : AddCircle (1 : ℝ)) = a := normal.symm_apply_apply a
  have hFourier (x : ℝ) : (e (x : AddCircle (1 : ℝ))).val =
      (Complex.ClosedUnitDisc.bdyPtOfReal x).val := by
    rw [show e = AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num) from rfl,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    rfl
  refine ⟨θ.val, by simpa only [zero_add] using θ.property, ?_⟩
  rw [← hFourier, hAngle]
  change z = (‖z‖ : ℝ) • (e (e.symm c)).val
  rw [e.apply_symm_apply]
  change z = (‖z‖ : ℝ) • (‖z‖⁻¹ • z)
  rw [smul_smul, mul_inv_cancel₀ hNorm, one_smul]

private theorem split_stock_angle (m : ℕ) (hm : 0 < m) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ (i : Fin m) (t : unitInterval), (i.val : ℝ) + t.val = (m : ℝ) * θ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let i := Nat.floor ((m : ℝ) * θ)
  have hi : (i : ℝ) ≤ (m : ℝ) * θ := Nat.floor_le (mul_nonneg hmR.le h0)
  have hi' : (m : ℝ) * θ < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hiLt : i < m := by exact_mod_cast hi.trans_lt (mul_lt_of_lt_one_right hmR h1)
  refine ⟨⟨i, hiLt⟩, ⟨(m : ℝ) * θ - i, sub_nonneg.mpr hi, by linarith⟩, ?_⟩
  change (i : ℝ) + ((m : ℝ) * θ - i) = (m : ℝ) * θ
  ring

/-- Every literal stock polygon point of norm one has an original side parameter. -/
theorem exists_stock_arc_of_norm_one (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (z : Complex.ClosedUnitDisc) (hz : ‖z.val‖ = 1) :
    ∃ (v : Corner p b) (t : unitInterval), z = (matching p b).arc v t := by
  let n := (orientableBoundaryWord p b).length
  have hn : 0 < n := word_pos p b hvalid
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨θ, hθ, hPolar⟩ := exists_stock_polar_angle z.val
  obtain ⟨v, t, hv⟩ := split_stock_angle n hn θ hθ.1 hθ.2
  have hAngle : ((v.val : ℝ) + t.val) / n = θ :=
    (div_eq_iff hnR).mpr (hv.trans (mul_comm _ _))
  refine ⟨v, t, Subtype.ext ?_⟩
  change z.val = (Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + t.val) / n)).val
  rw [hAngle]
  simpa only [hz, one_smul] using hPolar

/-- The closed-link coordinates fill an actual whole closed disk. -/
theorem closedVertexCoordinates_range (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    range (closedVertexCoordinates p b) = closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨⟨v, r, t⟩, rfl⟩
    change (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal
      (((closedLinkRank p b v.val : ℝ) + t.val) / ((4 * p + b : ℕ) : ℝ))).val ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg r.property.1, stockUnitPoint_norm, mul_one]
    exact r.property.2
  · intro hz
    let m := 4 * p + b
    have hm : 0 < m := by rcases hvalid with h | h <;> dsimp [m] <;> omega
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    obtain ⟨θ, hθ, hzθ⟩ := exists_stock_polar_angle z
    obtain ⟨i, t, hit⟩ := split_stock_angle m hm θ hθ.1 hθ.2
    let v := (closedLinkOrder p b).symm i
    have hrank : closedLinkRank p b v.val = i.val :=
      congrArg Fin.val ((closedLinkOrder p b).apply_symm_apply i)
    let r : unitInterval := ⟨‖z‖, norm_nonneg _, mem_closedBall_zero_iff.mp hz⟩
    refine ⟨⟨v, r, t⟩, ?_⟩
    change (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal
      (((closedLinkRank p b v.val : ℝ) + t.val) / m)).val = z
    have hAngle : ((i.val : ℝ) + t.val) / m = θ :=
      (div_eq_iff hmR).mpr (hit.trans (mul_comm _ _))
    rw [hrank, hAngle]
    exact hzθ.symm

theorem upper_stock_polar_angle {z : ℂ} (hz : 0 ≤ z.im) :
    ∃ θ ∈ Icc (0 : ℝ) (1 / 2), z = (‖z‖ : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal θ).val := by
  by_cases hz₀ : z = 0
  · subst z
    exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  obtain ⟨θ, hθ, hzθ⟩ := exists_stock_polar_angle z
  refine ⟨θ, ⟨hθ.1, ?_⟩, hzθ⟩
  by_contra! h
  have hLow : 0 < 2 * Real.pi * θ - Real.pi := by
    nlinarith [mul_pos Real.pi_pos (show 0 < 2 * θ - 1 by linarith)]
  have hHigh : 2 * Real.pi * θ - Real.pi < Real.pi := by
    nlinarith [mul_pos Real.pi_pos (show 0 < 1 - θ by linarith [hθ.2])]
  have hNeg : Real.sin (2 * Real.pi * θ) < 0 := by
    rw [show 2 * Real.pi * θ = (2 * Real.pi * θ - Real.pi) + Real.pi from by ring, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hLow hHigh)
  have hIm : z.im = ‖z‖ * Real.sin (2 * Real.pi * θ) := by
    calc
      z.im = ((‖z‖ : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal θ).val).im := congrArg Complex.im hzθ
      _ = _ := by
        rw [Complex.smul_im, stockUnitPoint_im, smul_eq_mul]
  have hzIm : 0 ≤ ‖z‖ * Real.sin (2 * Real.pi * θ) := by rwa [← hIm]
  exact not_lt_of_ge hzIm (mul_neg_of_pos_of_neg (norm_pos_iff.mpr hz₀) hNeg)

/-- The two sectors of the boundary link fill exactly a closed upper half disk. -/
theorem boundaryVertexCoordinates_range : range boundaryVertexCoordinates =
    (closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im}) := by
  ext z
  constructor
  · rintro ⟨⟨i, r, t⟩, rfl⟩
    let θ := ((i.val : ℝ) + t.val) / 4
    change ((r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal θ).val) ∈
      (closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im})
    constructor
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg r.property.1, stockUnitPoint_norm, mul_one]
      exact r.property.2
    · have hi : i.val ≤ 1 := by have := i.isLt; omega
      have hiR : (i.val : ℝ) ≤ 1 := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hθ₀ : 0 ≤ θ := by dsimp [θ]; linarith [t.property.1]
      have hθ₁ : θ ≤ 1 / 2 := by dsimp [θ]; linarith [t.property.2]
      change 0 ≤ ((r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal θ).val).im
      rw [Complex.smul_im, stockUnitPoint_im]
      exact mul_nonneg r.property.1 (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 1 - 2 * θ by linarith)]))
  · rintro ⟨hz, hIm⟩
    obtain ⟨θ, hθ, hzθ⟩ := upper_stock_polar_angle hIm
    let r : unitInterval := ⟨‖z‖, norm_nonneg _, mem_closedBall_zero_iff.mp hz⟩
    by_cases he : θ = 1 / 2
    · refine ⟨⟨1, r, 1⟩, ?_⟩
      change (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal
        ((((1 : Fin 2).val : ℝ) + (1 : unitInterval).val) / 4)).val = z
      have hEnd : (((1 : Fin 2).val : ℝ) + (1 : unitInterval).val) / 4 = θ := by
        rw [he]
        norm_num
      rw [hEnd]
      exact hzθ.symm
    · have hLt : θ < 1 / 2 := lt_of_le_of_ne hθ.2 he
      obtain ⟨i, t, hit⟩ := split_stock_angle 2 (by decide) (2 * θ) (by linarith [hθ.1]) (by linarith)
      norm_num at hit
      refine ⟨⟨i, r, t⟩, ?_⟩
      change (r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal (((i.val : ℝ) + t.val) / 4)).val = z
      rw [show ((i.val : ℝ) + t.val) / 4 = θ from by linarith [hit]]
      exact hzθ.symm

end WP.Topology.CanonicalOrientableBoundary


/-! A neighborhood of a raw stock vertex lies in its actual disk sector. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

private def stockWideAnnulus : Set Complex.ClosedUnitDisc :=
  {z | (7 : ℝ) / 8 < ‖z.val‖}

private theorem isOpen_stockWideAnnulus : IsOpen stockWideAnnulus :=
  isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)

private theorem stockWideAnnulus_norm_ne_zero (z : stockWideAnnulus) : ‖z.val.val‖ ≠ 0 := by
  have h : (7 : ℝ) / 8 < ‖z.val.val‖ := z.property
  linarith

private def stockDirection (z : stockWideAnnulus) : Circle :=
  ⟨‖z.val.val‖⁻¹ • z.val.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (stockWideAnnulus_norm_ne_zero z)])⟩

private theorem continuous_stockDirection : Continuous stockDirection := by
  apply Continuous.subtype_mk
  let f : stockWideAnnulus → ℂ := fun z => z.val.val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have hnorm : Continuous (fun z => ‖f z‖) := continuous_norm.comp hf
  exact (hnorm.inv₀ stockWideAnnulus_norm_ne_zero).smul hf

private def stockCircleAngle (a : ℝ) : Circle :=
  AddCircle.homeomorphCircle one_ne_zero (a : AddCircle (1 : ℝ))

private theorem stockCircleAngle_val (a : ℝ) :
    (stockCircleAngle a).val = (Complex.ClosedUnitDisc.bdyPtOfReal a).val := by
  rw [stockCircleAngle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rfl

private theorem isOpenMap_stockCircleAngle : IsOpenMap stockCircleAngle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).isOpenMap.comp
    (QuotientAddGroup.isOpenMap_coe : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)))

private theorem stockSectorPoint_of_coordinates (p b : ℕ) (v : Corner p b)
    (d s : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 8) (hs : |s| < 1 / 8) :
    ∃ r t : unitInterval, (cornerSectorPoint p b v r t).val =
      (1 - d : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal
        (((v.val : ℝ) + s) / (orientableBoundaryWord p b).length)).val := by
  let x := -(4 * s)
  let y := 4 * d
  let w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hwIm : w.im = y := by simp [w, Complex.mul_im]
  have hwRe : w.re = x := by simp [w, Complex.mul_re]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx' : |x| < 1 / 2 := by
    dsimp [x]
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  have hy' : |y| < 1 / 2 := by rw [abs_of_nonneg hy]; dsimp [y]; linarith
  have hw : ‖w‖ ≤ 1 := by
    have h := norm_add_le (x : ℂ) ((y : ℂ) * Complex.I)
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one] at h
    change ‖w‖ ≤ |x| + |y| at h
    linarith
  obtain ⟨a, ha, hwa⟩ := upper_stock_polar_angle (by rw [hwIm]; exact hy)
  let r : unitInterval := ⟨‖w‖, norm_nonneg _, hw⟩
  let t : unitInterval := ⟨2 * a, by linarith [ha.1], by linarith [ha.2]⟩
  have hAngle : 2 * Real.pi * a = Real.pi * t.val := by dsimp [t]; ring
  have hRe := congrArg Complex.re hwa
  have hIm := congrArg Complex.im hwa
  rw [hwRe, Complex.smul_re, stockUnitPoint_re, hAngle, smul_eq_mul] at hRe
  rw [hwIm, Complex.smul_im, stockUnitPoint_im, hAngle, smul_eq_mul] at hIm
  have hOffset : -(r.val / 4 * Real.cos (Real.pi * t.val)) = s := by
    change -(‖w‖ / 4 * Real.cos (Real.pi * t.val)) = s
    dsimp [x] at hRe
    linarith [hRe]
  have hDepth : r.val / 4 * Real.sin (Real.pi * t.val) = d := by
    change ‖w‖ / 4 * Real.sin (Real.pi * t.val) = d
    dsimp [y] at hIm
    linarith [hIm]
  refine ⟨r, t, ?_⟩
  change (1 - r.val / 4 * Real.sin (Real.pi * t.val) : ℝ) •
    (Complex.ClosedUnitDisc.bdyPtOfReal
      (((v.val : ℝ) - r.val / 4 * Real.cos (Real.pi * t.val)) /
        (orientableBoundaryWord p b).length)).val = _
  have hOffset' : (v.val : ℝ) - r.val / 4 * Real.cos (Real.pi * t.val) = v.val + s := by
    linarith only [hOffset]
  rw [hDepth, hOffset']

/-- Each raw original vertex has an open neighborhood in the literal closed
stock polygon, contained in the explicit compact sector based at this vertex. -/
theorem exists_stockCornerSector_open_neighborhood (p b : ℕ) (v : Corner p b) :
    ∃ U : Set Complex.ClosedUnitDisc, IsOpen U ∧ (matching p b).arc v 0 ∈ U ∧
      U ⊆ range (fun a : unitInterval × unitInterval => cornerSectorPoint p b v a.1 a.2) := by
  let n : ℝ := (orientableBoundaryWord p b).length
  have hnNat : 0 < (orientableBoundaryWord p b).length := Nat.zero_lt_of_lt v.isLt
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hnNat
  let center : ℝ := v.val / n
  let δ : ℝ := 1 / (8 * n)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A := stockCircleAngle '' Ioo (center - δ) (center + δ)
  let U := ((↑) : stockWideAnnulus → Complex.ClosedUnitDisc) '' (stockDirection ⁻¹' A)
  have hA : IsOpen A := isOpenMap_stockCircleAngle _ isOpen_Ioo
  have hU : IsOpen U :=
    isOpen_stockWideAnnulus.isOpenEmbedding_subtypeVal.isOpenMap _ (hA.preimage continuous_stockDirection)
  refine ⟨U, hU, ?_, ?_⟩
  · let z := (matching p b).arc v 0
    have hNorm : ‖z.val‖ = 1 := by
      simpa [z] using sideCollarPoint_norm p b v 0 0
    let a : stockWideAnnulus := ⟨z, by change (7 : ℝ) / 8 < ‖z.val‖; rw [hNorm]; norm_num⟩
    refine ⟨a, ?_, rfl⟩
    refine ⟨center, ⟨by linarith, by linarith⟩, ?_⟩
    apply Subtype.ext
    rw [stockCircleAngle_val]
    change (Complex.ClosedUnitDisc.bdyPtOfReal center).val = ‖z.val‖⁻¹ • z.val
    rw [hNorm, inv_one, one_smul]
    change _ = (Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + (0 : unitInterval).val) / n)).val
    simp [center]
  · rintro z ⟨a, ⟨θ, hθ, hAngle⟩, rfl⟩
    let d : ℝ := 1 - ‖a.val.val‖
    let s : ℝ := θ * n - v.val
    have hρ : ‖a.val.val‖ ≤ 1 := mem_closedBall_zero_iff.mp a.val.property
    have hd : 0 ≤ d := sub_nonneg.mpr hρ
    have hd' : d < 1 / 8 := by have h := a.property; change (7 : ℝ) / 8 < ‖a.val.val‖ at h; dsimp [d]; linarith
    have hCenter : center * n = v.val := div_mul_cancel₀ _ hn.ne'
    have hSmall : δ * n = 1 / 8 := by dsimp [δ]; field_simp
    have hs : |s| < 1 / 8 := by
      apply abs_lt.mpr
      have hLo := mul_lt_mul_of_pos_right hθ.1 hn
      have hHi := mul_lt_mul_of_pos_right hθ.2 hn
      rw [sub_mul, hCenter, hSmall] at hLo
      rw [add_mul, hCenter, hSmall] at hHi
      dsimp [s]
      constructor <;> linarith
    obtain ⟨r, t, hrt⟩ := stockSectorPoint_of_coordinates p b v d s hd hd' hs
    refine ⟨(r, t), Subtype.ext ?_⟩
    have hθ' : ((v.val : ℝ) + s) / n = θ := by
      apply (div_eq_iff hn.ne').mpr
      dsimp [s]
      ring
    have hDirection : (Complex.ClosedUnitDisc.bdyPtOfReal θ).val =
        ‖a.val.val‖⁻¹ • a.val.val := by
      simpa only [stockCircleAngle_val, stockDirection] using congrArg Subtype.val hAngle
    rw [hrt, hθ', hDirection]
    change (1 - (1 - ‖a.val.val‖) : ℝ) • (‖a.val.val‖⁻¹ • a.val.val) = a.val.val
    rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ (stockWideAnnulus_norm_ne_zero a), one_smul]

/-- The literal radial strip of an original side, restricted to any closed
parameter interval about an interior side point, contains an open neighborhood
of that original side point in the stock disk. -/
theorem exists_stockSideCollar_open_neighborhood (p b : ℕ) (v : Corner p b)
    (s : unitInterval) (a c : ℝ) (ha : 0 ≤ a) (hac : a < s.val) (hsc : s.val < c) (hc : c ≤ 1) :
    ∃ U : Set Complex.ClosedUnitDisc, IsOpen U ∧ (matching p b).arc v s ∈ U ∧
      ∀ z ∈ U, ∃ (t d : unitInterval), t.val ∈ Icc a c ∧ z = sideCollarPoint p b v t d := by
  let n : ℝ := (orientableBoundaryWord p b).length
  have hnNat : 0 < (orientableBoundaryWord p b).length := Nat.zero_lt_of_lt v.isLt
  have hn : 0 < n := by dsimp [n]; exact_mod_cast hnNat
  let lower : ℝ := ((v.val : ℝ) + a) / n
  let upper : ℝ := ((v.val : ℝ) + c) / n
  let A := stockCircleAngle '' Ioo lower upper
  let U := ((↑) : stockWideAnnulus → Complex.ClosedUnitDisc) '' (stockDirection ⁻¹' A)
  have hA : IsOpen A := isOpenMap_stockCircleAngle _ isOpen_Ioo
  have hU : IsOpen U :=
    isOpen_stockWideAnnulus.isOpenEmbedding_subtypeVal.isOpenMap _ (hA.preimage continuous_stockDirection)
  refine ⟨U, hU, ?_, ?_⟩
  · let z := (matching p b).arc v s
    have hz : ‖z.val‖ = 1 := by simpa [z] using sideCollarPoint_norm p b v s 0
    let w : stockWideAnnulus := ⟨z, by change (7 : ℝ) / 8 < ‖z.val‖; rw [hz]; norm_num⟩
    refine ⟨w, ?_, rfl⟩
    refine ⟨((v.val : ℝ) + s.val) / n, ⟨?_, ?_⟩, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith only [hac]) hn
    · exact div_lt_div_of_pos_right (by linarith only [hsc]) hn
    · apply Subtype.ext
      rw [stockCircleAngle_val]
      change z.val = ‖z.val‖⁻¹ • z.val
      rw [hz, inv_one, one_smul]
  · rintro z ⟨w, ⟨θ, hθ, hAngle⟩, rfl⟩
    let ρ := ‖w.val.val‖
    have hρ : ρ ≤ 1 := mem_closedBall_zero_iff.mp w.val.property
    have hAnnulus : (7 : ℝ) / 8 < ρ := w.property
    let D : ℝ := 4 * (1 - ρ)
    have hD : D ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [D]; linarith, by dsimp [D]; linarith⟩
    let T : ℝ := θ * n - v.val
    have hT : T ∈ Icc a c := by
      have hLo := (div_lt_iff₀ hn).mp hθ.1
      have hHi := (lt_div_iff₀ hn).mp hθ.2
      dsimp [T]
      exact ⟨by linarith, by linarith⟩
    let d : unitInterval := ⟨D, hD⟩
    let t : unitInterval := ⟨T, ha.trans hT.1, hT.2.trans hc⟩
    refine ⟨t, d, hT, Subtype.ext ?_⟩
    have hθ' : ((v.val : ℝ) + t.val) / n = θ := by
      apply (div_eq_iff hn.ne').mpr
      dsimp [t, T]
      ring
    have hDir : (Complex.ClosedUnitDisc.bdyPtOfReal θ).val = ρ⁻¹ • w.val.val := by
      simpa only [stockCircleAngle_val, stockDirection, ρ] using congrArg Subtype.val hAngle
    change w.val.val = (1 - d.val / 4 : ℝ) •
      (Complex.ClosedUnitDisc.bdyPtOfReal (((v.val : ℝ) + t.val) / n)).val
    rw [hθ', hDir, show 1 - d.val / 4 = ρ from by dsimp [d, D]; ring]
    rw [smul_smul, mul_inv_cancel₀ (stockWideAnnulus_norm_ne_zero w), one_smul]

end WP.Topology.CanonicalOrientableBoundary


/-! Open neighborhoods inside the compact stock vertex carriers. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification
open UniformMatching

theorem exists_rawCorner_of_projection_eq (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) {z : Complex.ClosedUnitDisc}
    (h : Quot.mk (OrientableRel p b) z = cornerPoint p b v) :
    ∃ w : Corner p b, z = (matching p b).arc w 0 ∧ cornerPoint p b w = cornerPoint p b v := by
  let M := matching p b
  have hn := word_pos p b hvalid
  have hm : Quot.mk M.relation z = Quot.mk M.relation (M.arc v 0) := by
    apply (matchingBenchmarkHomeomorph p b).injective
    simpa only [M, matchingBenchmarkHomeomorph_mk, cornerPoint] using h
  have hc (he : CornerPair M z (M.arc v 0)) :
      ∃ w : Corner p b, z = M.arc w 0 ∧ cornerPoint p b w = cornerPoint p b v := by
    obtain ⟨w, _, _, hzw, _⟩ := he
    refine ⟨w, hzw, ?_⟩
    rw [hzw] at h
    exact h
  rcases (eqvGen_iff_normal M hn _ _).mp (Quot.eqvGen_exact hm) with he | hr | he
  · exact ⟨v, he, rfl⟩
  · exact hc (CornerPair.symm M (relation_at_vertex M hn (relation_symm M hr) ⟨v, rfl⟩))
  · exact hc he

private theorem exists_open_subset_stockVertex_carrier (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (K : Set (Quot (OrientableRel p b)))
    (hK : ∀ w : Corner p b, cornerPoint p b w = cornerPoint p b v →
      ∀ r t : unitInterval, Quot.mk (OrientableRel p b) (cornerSectorPoint p b w r t) ∈ K) :
    ∃ U : Set (Quot (OrientableRel p b)), IsOpen U ∧ cornerPoint p b v ∈ U ∧ U ⊆ K := by
  classical
  let : T2Space (Quot (OrientableRel p b)) := orientable_quotient_t2 p b hvalid
  let q := Quot.mk (OrientableRel p b)
  let V : Corner p b → Set Complex.ClosedUnitDisc :=
    fun w => (exists_stockCornerSector_open_neighborhood p b w).choose
  have hV (w : Corner p b) : IsOpen (V w) ∧ (matching p b).arc w 0 ∈ V w ∧
      V w ⊆ range (fun a : unitInterval × unitInterval => cornerSectorPoint p b w a.1 a.2) :=
    (exists_stockCornerSector_open_neighborhood p b w).choose_spec
  let O := ⋃ w : {w : Corner p b // cornerPoint p b w = cornerPoint p b v}, V w.val
  have hO : IsOpen O := isOpen_iUnion fun w => (hV w.val).1
  let U := (q '' Oᶜ)ᶜ
  have hq : IsClosedMap q := continuous_quot_mk.isClosedMap
  refine ⟨U, (hq _ hO.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, he⟩
    obtain ⟨w, rfl, hw⟩ := exists_rawCorner_of_projection_eq p b hvalid v he
    exact hz (mem_iUnion.mpr ⟨⟨w, hw⟩, (hV w).2.1⟩)
  · intro y hy
    induction y using Quot.ind with
    | mk z =>
      have hz : z ∈ O := by
        by_contra hn
        exact hy ⟨z, hn, rfl⟩
      obtain ⟨w, hw⟩ := mem_iUnion.mp hz
      obtain ⟨⟨r, t⟩, he⟩ := (hV w.val).2.2 hw
      exact he ▸ hK w.val w.property r t

/-- The compact closed-vertex carrier contains an open neighborhood in the
actual stock quotient. -/
theorem exists_open_subset_closedVertex_carrier (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ∃ U : Set (Quot (OrientableRel p b)), IsOpen U ∧
      cornerPoint p b (base p b hvalid) ∈ U ∧ U ⊆ range (closedVertexProjection p b) := by
  apply exists_open_subset_stockVertex_carrier p b hvalid (base p b hvalid)
  intro w hw r t
  have hLabel := (cornerPoint_eq_iff p b hvalid w (base p b hvalid)).mp hw
  exact ⟨⟨⟨w, hLabel.trans (label_base p b hvalid)⟩, r, t⟩, rfl⟩

/-- Each compact free-boundary vertex carrier contains an open neighborhood
in the original stock quotient. -/
theorem exists_open_subset_boundaryVertex_carrier (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) :
    ∃ U : Set (Quot (OrientableRel p b)), IsOpen U ∧
      cornerPoint p b (B p b j 1) ∈ U ∧ U ⊆ range (boundaryVertexProjection p b j) := by
  apply exists_open_subset_stockVertex_carrier p b hvalid (B p b j 1)
  intro w hw r t
  rcases (boundaryLink_corners p b hvalid j w).mp hw with rfl | rfl
  · exact ⟨⟨0, r, t⟩, rfl⟩
  · exact ⟨⟨1, r, t⟩, rfl⟩

end WP.Topology.CanonicalOrientableBoundary


/-! The original disk interior embeds openly in the stock quotient. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification
open UniformMatching

theorem stockArc_norm (p b : ℕ) (v : Corner p b) (s : unitInterval) :
    ‖((matching p b).arc v s).val‖ = 1 := by
  simpa using sideCollarPoint_norm p b v s 0

theorem stockQuotient_eq_iff_normal (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (z w : Complex.ClosedUnitDisc) :
    Quot.mk (OrientableRel p b) z = Quot.mk (OrientableRel p b) w ↔
      NormalRelation (matching p b) z w := by
  have h := (matchingBenchmarkHomeomorph p b).injective.eq_iff
    (a := Quot.mk (matching p b).relation z) (b := Quot.mk (matching p b).relation w)
  rw [matchingBenchmarkHomeomorph_mk, matchingBenchmarkHomeomorph_mk] at h
  exact h.trans ⟨fun he => (eqvGen_iff_normal _ (word_pos p b hvalid) z w).mp (Quot.eqvGen_exact he),
    fun he => Quot.eqvGen_sound ((eqvGen_iff_normal _ (word_pos p b hvalid) z w).mpr he)⟩

theorem stockQuotient_eq_of_interior (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {z w : Complex.ClosedUnitDisc} (hz : ‖z.val‖ < 1)
    (he : Quot.mk (OrientableRel p b) z = Quot.mk (OrientableRel p b) w) : z = w := by
  rcases (stockQuotient_eq_iff_normal p b hvalid z w).mp he with h | ⟨v, _, s, h, _⟩ | ⟨v, _, _, h, _⟩
  · exact h
  · rw [h, stockArc_norm] at hz
    exact False.elim (lt_irrefl _ hz)
  · rw [h, stockArc_norm] at hz
    exact False.elim (lt_irrefl _ hz)

private def stockBallInclusion : ball (0 : ℂ) 1 → Complex.ClosedUnitDisc :=
  inclusion ball_subset_closedBall

def stockInteriorProjection (p b : ℕ) : ball (0 : ℂ) 1 → Quot (OrientableRel p b) :=
  Quot.mk (OrientableRel p b) ∘ stockBallInclusion

theorem stockInteriorProjection_isOpenEmbedding (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    IsOpenEmbedding (stockInteriorProjection p b) := by
  let q := Quot.mk (OrientableRel p b)
  have hin : IsOpenEmbedding stockBallInclusion :=
    IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp hin.continuous)
  · intro a c h
    exact hin.injective (stockQuotient_eq_of_interior p b hvalid
      (mem_ball_zero_iff.mp a.property) h)
  · intro V hV
    have hPre : q ⁻¹' (q '' (stockBallInclusion '' V)) = stockBallInclusion '' V := by
      ext z
      constructor
      · rintro ⟨a, ⟨w, hw, rfl⟩, he⟩
        exact ⟨w, hw, stockQuotient_eq_of_interior p b hvalid
          (mem_ball_zero_iff.mp w.property) he⟩
      · exact fun hz => subset_preimage_image q _ hz
    have hq : IsQuotientMap q := isQuotientMap_quot_mk
    have hImage : stockInteriorProjection p b '' V = q '' (stockBallInclusion '' V) := by
      rw [image_image]
      rfl
    change IsOpen (stockInteriorProjection p b '' V)
    rw [hImage]
    apply hq.isCoinducing.isOpen_preimage.mp
    rw [hPre]
    exact hin.isOpenMap _ hV

theorem stockInteriorProjection_not_mem_freeSideSet (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (z : ball (0 : ℂ) 1) : stockInteriorProjection p b z ∉ freeSideSet p b := by
  intro hz
  obtain ⟨j, s, hs⟩ : ∃ (j : Fin b) (s : unitInterval),
      freeArc p b j s = stockInteriorProjection p b z := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨s, hs⟩ := hj
    exact ⟨j, s, hs⟩
  have h := stockQuotient_eq_of_interior p b hvalid (mem_ball_zero_iff.mp z.property) hs.symm
  have hNorm : ‖z.val‖ = 1 := by
    change ‖(stockBallInclusion z).val‖ = 1
    rw [h, stockArc_norm]
  exact (mem_ball_zero_iff.mp z.property).ne hNorm

/-- Every actual quotient image of an original interior point has an open
complex chart entirely within the original interior's quotient image. -/
theorem exists_stockInterior_complexChart (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (z : Complex.ClosedUnitDisc) (hz : ‖z.val‖ < 1) :
    ∃ e : OpenPartialHomeomorph (Quot (OrientableRel p b)) ℂ,
      Quot.mk (OrientableRel p b) z ∈ e.source ∧
      ∀ x ∈ e.source, x ∉ freeSideSet p b := by
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let : Nonempty (ball (0 : ℂ) 1) := ⟨z₀⟩
  let f := (stockInteriorProjection_isOpenEmbedding p b hvalid).toOpenPartialHomeomorph
    (stockInteriorProjection p b)
  let g := (isOpen_ball (x := (0 : ℂ)) (ε := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    ((↑) : ball (0 : ℂ) 1 → ℂ)
  refine ⟨f.symm.trans g, ⟨?_, mem_univ _⟩, ?_⟩
  · change Quot.mk (OrientableRel p b) z ∈ f.target
    dsimp only [f]
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨z.val, mem_ball_zero_iff.mpr hz⟩, rfl⟩
  · intro x hx
    have hxf : x ∈ f.target := hx.1
    dsimp only [f] at hxf
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hxf
    obtain ⟨a, rfl⟩ := hxf
    exact stockInteriorProjection_not_mem_freeSideSet p b hvalid a

end WP.Topology.CanonicalOrientableBoundary


/-! The exact original side fibers, away from the original vertices. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification
open UniformMatching

theorem stockArc_interior_raw_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) (s t : unitInterval) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (h : (matching p b).arc v s = (matching p b).arc w t) : v = w ∧ s = t := by
  rcases (arc_eq_iff (matching p b) (word_pos p b hvalid) v w s t).mp h with h | ⟨he, _, _⟩ | ⟨he, _, _⟩
  · exact h
  · exact False.elim (h1 he)
  · exact False.elim (h0 he)

theorem stockQuotient_norm_eq (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {z w : Complex.ClosedUnitDisc}
    (he : Quot.mk (OrientableRel p b) z = Quot.mk (OrientableRel p b) w) :
    ‖z.val‖ = ‖w.val‖ := by
  rcases (stockQuotient_eq_iff_normal p b hvalid z w).mp he with h | ⟨v, _, s, h, h'⟩ |
    ⟨v, w, _, h, h'⟩
  · rw [h]
  · rw [h, h', stockArc_norm, stockArc_norm]
  · rw [h, h', stockArc_norm, stockArc_norm]

theorem stockArc_interior_quotient_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (s : unitInterval) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (z : Complex.ClosedUnitDisc) :
    Quot.mk (OrientableRel p b) ((matching p b).arc v s) = Quot.mk (OrientableRel p b) z ↔
      z = (matching p b).arc v s ∨
      (mate p b v ≠ v ∧ z = (matching p b).arc (mate p b v) (unitInterval.symm s)) := by
  rw [stockQuotient_eq_iff_normal p b hvalid]
  constructor
  · rintro (he | ⟨w, hw, t, hvt, hzt⟩ | ⟨w, _, _, hw, _⟩)
    · exact Or.inl he.symm
    · obtain ⟨rfl, rfl⟩ := stockArc_interior_raw_fiber p b hvalid v w s t h0 h1 hvt
      exact Or.inr ⟨hw, hzt⟩
    · exact False.elim (h0 (stockArc_interior_raw_fiber p b hvalid v w s 0 h0 h1 hw).2)
  · rintro (rfl | ⟨hv, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨v, hv, s, rfl, rfl⟩)

theorem stockSideCollar_raw_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) (s t d : unitInterval) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (he : sideCollarPoint p b v s d = sideCollarPoint p b w t d) :
    v = w ∧ s = t := by
  have hd : (1 - d.val / 4 : ℝ) ≠ 0 := by linarith [d.property.2]
  have h := congrArg Subtype.val he
  change (1 - d.val / 4 : ℝ) • ((matching p b).arc v s).val =
    (1 - d.val / 4 : ℝ) • ((matching p b).arc w t).val at h
  have h' := congrArg (fun z : ℂ => (1 - d.val / 4 : ℝ)⁻¹ • z) h
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hd, one_smul, one_smul] at h'
  exact stockArc_interior_raw_fiber p b hvalid v w s t h0 h1 (Subtype.ext h')

theorem symm_off_endpoints (s : unitInterval) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    unitInterval.symm s ≠ 0 ∧ unitInterval.symm s ≠ 1 := by
  constructor
  · intro h
    apply h1
    simpa using congrArg unitInterval.symm h
  · intro h
    apply h0
    simpa using congrArg unitInterval.symm h

theorem stockSideCollar_quotient_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) (s t d e : unitInterval) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Quot.mk (OrientableRel p b) (sideCollarPoint p b v s d) =
        Quot.mk (OrientableRel p b) (sideCollarPoint p b w t e) ↔
      d = e ∧ ((v = w ∧ s = t) ∨
        (d = 0 ∧ mate p b v ≠ v ∧ w = mate p b v ∧ t = unitInterval.symm s)) := by
  constructor
  · intro h
    have hn := stockQuotient_norm_eq p b hvalid h
    rw [sideCollarPoint_norm, sideCollarPoint_norm] at hn
    have hd : d = e := Subtype.ext (by linarith only [hn])
    subst e
    refine ⟨rfl, ?_⟩
    by_cases hd : d = 0
    · subst d
      simp only [sideCollarPoint_zero] at h
      rcases (stockArc_interior_quotient_fiber p b hvalid v s h0 h1 _).mp h with he | ⟨hv, he⟩
      · exact Or.inl (stockArc_interior_raw_fiber p b hvalid v w s t h0 h1 he.symm)
      · have hs := symm_off_endpoints s h0 h1
        obtain ⟨hw, ht⟩ := stockArc_interior_raw_fiber p b hvalid _ w _ t hs.1 hs.2 he.symm
        exact Or.inr ⟨rfl, hv, hw.symm, ht.symm⟩
    · have hd' : 0 < d.val := lt_of_le_of_ne d.property.1
        (fun he => hd (Subtype.ext he.symm))
      have hInterior : ‖(sideCollarPoint p b v s d).val‖ < 1 := by
        rw [sideCollarPoint_norm]
        linarith
      exact Or.inl (stockSideCollar_raw_fiber p b hvalid v w s t d h0 h1
        (stockQuotient_eq_of_interior p b hvalid hInterior h))
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, hv, rfl, rfl⟩⟩
    · rfl
    · exact sideCollarPoint_seam p b v hv s

theorem stockMate_fixed_iff (p b : ℕ) (v : Corner p b) :
    mate p b v = v ↔ ∃ j : Fin b, v = B p b j 1 := by
  constructor
  · intro h
    rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
    · rw [mate_H] at h
      have he := congrArg Fin.val h
      simp only [H, orientableHandlePosition_val] at he
      fin_cases k <;> norm_num at he
    · rw [mate_B] at h
      have he := congrArg Fin.val h
      simp only [B, orientableBoundaryPosition_val] at he
      fin_cases k
      · norm_num at he
      · exact ⟨j, rfl⟩
      · norm_num at he
  · rintro ⟨j, rfl⟩
    rw [mate_B]
    rfl

theorem stockSideCollar_mem_freeSideSet_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (s d : unitInterval) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Quot.mk (OrientableRel p b) (sideCollarPoint p b v s d) ∈ freeSideSet p b ↔
      d = 0 ∧ mate p b v = v := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨t, ht⟩ := hj
    have hn := stockQuotient_norm_eq p b hvalid ht.symm
    change ‖(sideCollarPoint p b v s d).val‖ = ‖((matching p b).arc (B p b j 1) t).val‖ at hn
    rw [sideCollarPoint_norm, stockArc_norm] at hn
    have hd : d = 0 := Subtype.ext (by change d.val = 0; linarith only [hn])
    subst d
    change Quot.mk (OrientableRel p b) ((matching p b).arc (B p b j 1) t) =
      Quot.mk (OrientableRel p b) (sideCollarPoint p b v s 0) at ht
    rw [sideCollarPoint_zero] at ht
    refine ⟨rfl, ?_⟩
    rcases (stockArc_interior_quotient_fiber p b hvalid v s h0 h1 _).mp ht.symm with h | ⟨hv, h⟩
    · have hEq := (stockArc_interior_raw_fiber p b hvalid v (B p b j 1) s t h0 h1 h.symm).1
      exact (stockMate_fixed_iff p b v).mpr ⟨j, hEq⟩
    · have hs := symm_off_endpoints s h0 h1
      have hEq := (stockArc_interior_raw_fiber p b hvalid (mate p b v) (B p b j 1) _ t hs.1 hs.2 h.symm).1
      have hFixed := (stockMate_fixed_iff p b (mate p b v)).mpr ⟨j, hEq⟩
      rw [mate_involutive] at hFixed
      exact False.elim (hv hFixed.symm)
  · rintro ⟨rfl, hMate⟩
    obtain ⟨j, rfl⟩ := (stockMate_fixed_iff p b v).mp hMate
    rw [sideCollarPoint_zero]
    exact mem_iUnion.mpr ⟨j, ⟨s, rfl⟩⟩

end WP.Topology.CanonicalOrientableBoundary


/-! The closed link and the free-boundary link meet the exact original
free-side subset in their prescribed places. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification
open UniformMatching

theorem stockCornerPoint_mem_freeSideSet_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v : Corner p b) :
    cornerPoint p b v ∈ freeSideSet p b ↔ ∃ j : Fin b, label p b v = some j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨t, ht⟩ := hj
    obtain ⟨w, hRaw, _⟩ := exists_rawCorner_of_projection_eq p b hvalid v ht
    have hst : t = 0 ∨ t = 1 := by
      exact ((vertex_arc_iff (matching p b) (word_pos p b hvalid) w (B p b j 1) t).mp hRaw.symm).imp
        And.left And.left
    have hEq : cornerPoint p b v = cornerPoint p b (B p b j 1) := by
      rcases hst with rfl | rfl
      · exact ht.symm
      · exact ht.symm.trans (freeArc_join p b hvalid j)
    exact ⟨j, ((cornerPoint_eq_iff p b hvalid _ _).mp hEq).trans (by rw [label_B]; rfl)⟩
  · rintro ⟨j, hj⟩
    have hEq : cornerPoint p b v = cornerPoint p b (B p b j 1) :=
      (cornerPoint_eq_iff p b hvalid _ _).mpr (by rw [label_B]; exact hj)
    exact mem_iUnion.mpr ⟨j, ⟨0, hEq.symm⟩⟩

private theorem stockArc_mem_freeSideSet_of_mate_eq (p b : ℕ) (v : Corner p b)
    (s : unitInterval) (hv : mate p b v = v) :
    Quot.mk (OrientableRel p b) ((matching p b).arc v s) ∈ freeSideSet p b := by
  obtain ⟨j, rfl⟩ := (stockMate_fixed_iff p b v).mp hv
  exact mem_iUnion.mpr ⟨j, ⟨s, rfl⟩⟩

/-- In the original quotient only corners with a free label and the actual
free rays contribute to the given free-side subset. -/
theorem stockCornerSector_mem_freeSideSet_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (r t : unitInterval) :
    Quot.mk (OrientableRel p b) (cornerSectorPoint p b v r t) ∈ freeSideSet p b ↔
      (r = 0 ∧ ∃ j : Fin b, label p b v = some j) ∨
      (r ≠ 0 ∧ ((t = 1 ∧ mate p b v = v) ∨
        (t = 0 ∧ ∃ i : Corner p b, next i = v ∧ mate p b i = i))) := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact Or.inl ⟨hr, (stockCornerPoint_mem_freeSideSet_iff p b hvalid v).mp
        (by simpa only [hr, cornerSectorPoint_tip, cornerPoint] using h)⟩
    · have hNorm : ‖(cornerSectorPoint p b v r t).val‖ = 1 := by
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        obtain ⟨a, ha⟩ := hj
        exact (stockQuotient_norm_eq p b hvalid ha.symm).trans (stockArc_norm p b (B p b j 1) a)
      obtain ⟨i, a, hRaw, ha₀, ha₁, hRay⟩ := cornerSectorPoint_original_ray p b v r t hr hNorm
      have hF : Quot.mk (OrientableRel p b) (sideCollarPoint p b i a 0) ∈ freeSideSet p b := by
        rwa [sideCollarPoint_zero, ← hRaw]
      have hFixed := ((stockSideCollar_mem_freeSideSet_iff p b hvalid i a 0 ha₀ ha₁).mp hF).2
      rcases hRay with ⟨ht, rfl, _⟩ | ⟨ht, hv, _⟩
      · exact Or.inr ⟨hr, Or.inl ⟨ht, hFixed⟩⟩
      · exact Or.inr ⟨hr, Or.inr ⟨ht, i, hv, hFixed⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨_, ⟨rfl, h⟩ | ⟨rfl, i, rfl, h⟩⟩)
    · simpa only [cornerSectorPoint_tip, cornerPoint] using
        (stockCornerPoint_mem_freeSideSet_iff p b hvalid v).mpr h
    · rw [cornerSectorPoint_outgoing]
      exact stockArc_mem_freeSideSet_of_mate_eq p b v _ h
    · rw [cornerSectorPoint_incoming]
      exact stockArc_mem_freeSideSet_of_mate_eq p b i _ h

theorem stockClosedVertexProjection_not_mem_freeSideSet (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (x : ClosedVertexParameters p b) : closedVertexProjection p b x ∉ freeSideSet p b := by
  rcases x with ⟨⟨v, hv⟩, r, t⟩
  intro h
  rcases (stockCornerSector_mem_freeSideSet_iff p b hvalid v r t).mp h with
    ⟨_, j, hj⟩ | ⟨_, ⟨_, hm⟩ | ⟨_, i, he, hm⟩⟩
  · rw [hv] at hj
    cases hj
  · obtain ⟨j, rfl⟩ := (stockMate_fixed_iff p b v).mp hm
    simp [label_B] at hv
  · obtain ⟨j, rfl⟩ := (stockMate_fixed_iff p b i).mp hm
    rw [(boundaryLink_seams p b j).2.1] at he
    rw [← he] at hv
    simp [label_B] at hv

private theorem stockBoundarySector_angle_sin_zero_iff (i : Fin 2) (t : unitInterval) :
    Real.sin (2 * Real.pi * (((i.val : ℝ) + t.val) / 4)) = 0 ↔
      (i = 0 ∧ t = 0) ∨ (i = 1 ∧ t = 1) := by
  have hLower : (0 : ℝ) ≤ (i.val : ℝ) + t.val := add_nonneg (Nat.cast_nonneg _) t.property.1
  have hi : i.val ≤ 1 := by have := i.isLt; omega
  have hi' : (i.val : ℝ) ≤ 1 := by exact_mod_cast hi
  have hUpper : (i.val : ℝ) + t.val ≤ 2 := by linarith [t.property.2]
  have hAngle :
      (Real.sin (2 * Real.pi * (((i.val : ℝ) + t.val) / 4)) = 0) ↔
        (i.val : ℝ) + t.val = 0 ∨ (i.val : ℝ) + t.val = 2 := by
    constructor
    · intro h
      by_cases h₀ : (i.val : ℝ) + t.val = 0
      · exact Or.inl h₀
      by_cases h₁ : (i.val : ℝ) + t.val = 2
      · exact Or.inr h₁
      have hPos : 0 < (i.val : ℝ) + t.val := lt_of_le_of_ne hLower (fun hEq => h₀ hEq.symm)
      have hLt : (i.val : ℝ) + t.val < 2 := lt_of_le_of_ne hUpper h₁
      have hLowAngle : 0 < 2 * Real.pi * (((i.val : ℝ) + t.val) / 4) := by positivity
      have hHighAngle : 2 * Real.pi * (((i.val : ℝ) + t.val) / 4) < Real.pi := by
        nlinarith [mul_pos Real.pi_pos (show 0 < 2 - ((i.val : ℝ) + t.val) from sub_pos.mpr hLt)]
      exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hLowAngle hHighAngle).ne' h)
    · rintro (h | h)
      · rw [h]
        simp
      · rw [h, show 2 * Real.pi * ((2 : ℝ) / 4) = Real.pi from by ring, Real.sin_pi]
  rw [hAngle]
  fin_cases i
  · constructor
    · rintro (h | h)
      · exact Or.inl ⟨rfl, Subtype.ext (by simpa using h)⟩
      · have h' : t.val = 2 := by simpa using h
        linarith [t.property.2]
    · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
      · left
        norm_num
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h)
  · constructor
    · rintro (h | h)
      · have h' : (1 : ℝ) + t.val = 0 := by simpa using h
        linarith [t.property.1]
      · have h' : (1 : ℝ) + t.val = 2 := by simpa using h
        exact Or.inr ⟨rfl, Subtype.ext (by change t.val = 1; linarith)⟩
    · rintro (⟨h, _⟩ | ⟨_, rfl⟩)
      · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h)
      · right
        norm_num

theorem stockBoundaryVertexProjection_free_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) (x : BoundaryVertexParameters) :
    boundaryVertexProjection p b j x ∈ freeSideSet p b ↔ (boundaryVertexCoordinates x).im = 0 := by
  rcases x with ⟨i, r, t⟩
  have hIm : (boundaryVertexCoordinates ⟨i, r, t⟩).im = 0 ↔
      r = 0 ∨ (i = 0 ∧ t = 0) ∨ (i = 1 ∧ t = 1) := by
    change ((r.val : ℝ) • (Complex.ClosedUnitDisc.bdyPtOfReal
      (((i.val : ℝ) + t.val) / 4)).val).im = 0 ↔ _
    rw [Complex.smul_im, smul_eq_mul, stockUnitPoint_im, mul_eq_zero, stockBoundarySector_angle_sin_zero_iff]
    exact or_congr (show r.val = 0 ↔ r = 0 from
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) Iff.rfl
  rw [hIm]
  change Quot.mk (OrientableRel p b) (cornerSectorPoint p b (boundarySectorCorner p b j i) r t) ∈
    freeSideSet p b ↔ _
  rw [stockCornerSector_mem_freeSideSet_iff p b hvalid]
  have ⟨hFixed, hNext, hNotFixed, _⟩ := boundaryLink_seams p b j
  have hPred : ∃ v : Corner p b, next v = B p b j 2 ∧ mate p b v = v :=
    ⟨B p b j 1, hNext, hFixed⟩
  have hNoPred : ¬∃ v : Corner p b, next v = B p b j 1 ∧ mate p b v = v := by
    rintro ⟨v, hv, hFixedV⟩
    obtain ⟨k, rfl⟩ := (stockMate_fixed_iff p b v).mp hFixedV
    rw [(boundaryLink_seams p b k).2.1] at hv
    have h := congrArg Fin.val hv
    simp only [B, orientableBoundaryPosition_val] at h
    omega
  fin_cases i
  · by_cases hr : r = 0 <;> simp [boundarySectorCorner, label_B, hNotFixed, hPred, hr]
  · by_cases hr : r = 0 <;> simp [boundarySectorCorner, label_B, hFixed, hNoPred, hr]

end WP.Topology.CanonicalOrientableBoundary


/-! Open charts inside the actual compact vertex carriers. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

/-- An identified carrier homeomorphism yields an actual open chart where
the original point and its coordinate lie in ambient open subsets. -/
theorem exists_openChart_of_carrier_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K U : Set X} {L V : Set Y} (e : K ≃ₜ L)
    (hU : IsOpen U) (hV : IsOpen V) (hUK : U ⊆ K) (hVL : V ⊆ L)
    (x : K) (hx : x.val ∈ U) (hy : (e x).val ∈ V) :
    ∃ c : OpenPartialHomeomorph X Y, x.val ∈ c.source ∧
      ∀ z ∈ c.source, ∃ hz : z ∈ K, c z = (e ⟨z, hz⟩).val := by
  let x₀ : U := ⟨x.val, hx⟩
  let y₀ : V := ⟨(e x).val, hy⟩
  let : Nonempty U := ⟨x₀⟩
  let : Nonempty V := ⟨y₀⟩
  let : Nonempty Y := ⟨y₀.val⟩
  let iU := (IsOpenEmbedding.inclusion hUK (hU.preimage continuous_subtype_val)).toOpenPartialHomeomorph
    (inclusion hUK)
  let iV := (IsOpenEmbedding.inclusion hVL (hV.preimage continuous_subtype_val)).toOpenPartialHomeomorph
    (inclusion hVL)
  let jV := hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑) : V → Y)
  let a := iU.trans e.toOpenPartialHomeomorph
  let b := a.trans iV.symm
  let c := b.trans jV
  let q := c.lift_openEmbedding hU.isOpenEmbedding_subtypeVal
  have ha (u : U) : a u = e (inclusion hUK u) := rfl
  have hb (u : U) (hu : u ∈ b.source) : inclusion hVL (b u) = a u := by
    have hu' : a u ∈ iV.target := hu.2
    change iV (iV.symm (a u)) = a u
    exact iV.right_inv hu'
  refine ⟨q, ?_, ?_⟩
  · refine ⟨x₀, ⟨⟨⟨mem_univ _, mem_univ _⟩, ?_⟩, mem_univ _⟩, rfl⟩
    change a x₀ ∈ iV.target
    rw [ha]
    change e x ∈ iV.target
    dsimp only [iV]
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨y₀, Subtype.ext rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hVal := congrArg Subtype.val (hb u hu.1)
    refine ⟨hUK u.property, ?_⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact hVal.trans (congrArg Subtype.val (ha u))

/-- The closed stock vertex has an actual open complex chart centered
at the original common corner point. -/
theorem exists_closedVertex_complexChart (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ∃ e : OpenPartialHomeomorph (Quot (OrientableRel p b)) ℂ,
      cornerPoint p b (base p b hvalid) ∈ e.source ∧ e (cornerPoint p b (base p b hvalid)) = 0 ∧
      ∀ z ∈ e.source, z ∉ freeSideSet p b := by
  obtain ⟨U, hU, hMem, hUK⟩ := exists_open_subset_closedVertex_carrier p b hvalid
  obtain ⟨e, he⟩ := exists_closedVertex_compactSectorHomeomorph p b hvalid
  let x : ClosedVertexParameters p b := ⟨⟨base p b hvalid, label_base p b hvalid⟩, 0, 0⟩
  have hx : closedVertexProjection p b x = cornerPoint p b (base p b hvalid) := by
    simp [x, closedVertexProjection, cornerPoint]
  have hZero : closedVertexCoordinates p b x = 0 := by simp [x, closedVertexCoordinates, closedSectorCoordinate]
  let a : range (closedVertexProjection p b) := ⟨closedVertexProjection p b x, mem_range_self x⟩
  have ha : (e a).val = 0 := (he x).trans hZero
  have hball : ball (0 : ℂ) 1 ⊆ range (closedVertexCoordinates p b) := by
    rw [closedVertexCoordinates_range p b hvalid]
    exact ball_subset_closedBall
  obtain ⟨c, hc, hCoordinates⟩ := exists_openChart_of_carrier_homeomorph e hU isOpen_ball hUK
    hball a (by simpa only [a, hx] using hMem) (by rw [ha]; exact mem_ball_self zero_lt_one)
  obtain ⟨_, hCenter⟩ := hCoordinates a.val hc
  rw [← hx]
  refine ⟨c, hc, hCenter.trans ha, ?_⟩
  intro z hz
  obtain ⟨hzK, _⟩ := hCoordinates z hz
  obtain ⟨w, rfl⟩ := hzK
  exact stockClosedVertexProjection_not_mem_freeSideSet p b hvalid w

/-- The closed upper half plane, with the topology from the original
complex-coordinate plane. -/
abbrev StockComplexHalfPlane := {z : ℂ // 0 ≤ z.im}

/-- The originally free stock vertex has an actual open half-plane chart
centered at the exact original common corner point. -/
theorem exists_boundaryVertex_halfPlaneChart (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) :
    ∃ e : OpenPartialHomeomorph (Quot (OrientableRel p b)) StockComplexHalfPlane,
      cornerPoint p b (B p b j 1) ∈ e.source ∧ (e (cornerPoint p b (B p b j 1))).val = 0 ∧
      ∀ z ∈ e.source, z ∈ freeSideSet p b ↔ (e z).val.im = 0 := by
  obtain ⟨U, hU, hMem, hUK⟩ := exists_open_subset_boundaryVertex_carrier p b hvalid j
  obtain ⟨e₀, he₀⟩ := exists_boundaryVertex_compactSectorHomeomorph p b hvalid j
  let L : Set StockComplexHalfPlane := Subtype.val ⁻¹' closedBall (0 : ℂ) 1
  have hRange := boundaryVertexCoordinates_range
  let f : range boundaryVertexCoordinates ≃ₜ L := {
    toFun := fun z => by
      have hz : z.val ∈ closedBall (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ w.im} := by
        rw [← hRange]
        exact z.property
      exact ⟨⟨z.val, hz.2⟩, hz.1⟩
    invFun := fun z => by
      refine ⟨z.val.val, ?_⟩
      rw [hRange]
      exact ⟨z.property, z.val.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e := e₀.trans f
  let x : BoundaryVertexParameters := ⟨1, 0, 0⟩
  have hx : boundaryVertexProjection p b j x = cornerPoint p b (B p b j 1) := by
    simp [x, boundaryVertexProjection, boundarySectorCorner, cornerPoint]
  have hZero : boundaryVertexCoordinates x = 0 := by simp [x, boundaryVertexCoordinates, boundarySectorCoordinate]
  let a : range (boundaryVertexProjection p b j) := ⟨boundaryVertexProjection p b j x, mem_range_self x⟩
  have ha : (e a).val.val = 0 := (he₀ x).trans hZero
  let V : Set StockComplexHalfPlane := Subtype.val ⁻¹' ball (0 : ℂ) 1
  have hV : IsOpen V := isOpen_ball.preimage continuous_subtype_val
  have hVL : V ⊆ L := preimage_mono ball_subset_closedBall
  obtain ⟨c, hc, hCoordinates⟩ := exists_openChart_of_carrier_homeomorph e hU hV hUK
    hVL a (by simpa only [a, hx] using hMem)
      (by change (e a).val.val ∈ ball 0 1; rw [ha]; exact mem_ball_self zero_lt_one)
  obtain ⟨_, hCenter⟩ := hCoordinates a.val hc
  rw [← hx]
  refine ⟨c, hc, (congrArg Subtype.val hCenter).trans ha, ?_⟩
  intro z hz
  obtain ⟨hzK, hE⟩ := hCoordinates z hz
  obtain ⟨w, rfl⟩ := hzK
  have hVal : (c (boundaryVertexProjection p b j w)).val = boundaryVertexCoordinates w :=
    (congrArg Subtype.val hE).trans (he₀ w)
  rw [hVal]
  exact stockBoundaryVertexProjection_free_iff p b hvalid j w

end WP.Topology.CanonicalOrientableBoundary


/-! The closed case of the stock atlas on the literal unit two-sphere. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology
open scoped Manifold

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces

def stockEuclideanTwoProduct : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x 1, x 0)
  invFun x := WithLp.toLp 2 ![x.2, x.1]
  left_inv x := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stockPositiveHalfSpace (x : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 ![Real.exp (x 0), x 1], (Real.exp_pos _).le⟩

def stockNormalFirstProduct : ℝ × Ici (0 : ℝ) ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨WithLp.toLp 2 ![p.2.val, p.1], p.2.property⟩
  invFun v := (v.val 1, ⟨v.val 0, v.property⟩)
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem stockPositiveHalfSpace_isOpenEmbedding : IsOpenEmbedding stockPositiveHalfSpace := by
  let f : ℝ → Ici (0 : ℝ) := fun x => ⟨Real.exp x, (Real.exp_pos _).le⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_isEmbedding_isOpenMap
      (IsEmbedding.of_comp (Real.continuous_exp.subtype_mk _) continuous_subtype_val
        Real.isOpenEmbedding_exp.isEmbedding)
      (Real.isOpenEmbedding_exp.isOpenMap.codRestrict _)
  exact stockNormalFirstProduct.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap hf).comp stockEuclideanTwoProduct.isOpenEmbedding)

private def stockSphereChart (x : SphereRepresentative) :
    OpenPartialHomeomorph SphereRepresentative (EuclideanHalfSpace 2) :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
    (stockPositiveHalfSpace_isOpenEmbedding.toOpenPartialHomeomorph stockPositiveHalfSpace)

private theorem stockSphereChart_mem_source (x : SphereRepresentative) :
    x ∈ (stockSphereChart x).source :=
  ⟨mem_chart_source _ x, mem_univ _⟩

@[instance_reducible]
private def stockSphereChartedSpace :
    ChartedSpace (EuclideanHalfSpace 2) SphereRepresentative where
  atlas := range stockSphereChart
  chartAt := stockSphereChart
  mem_chart_source := stockSphereChart_mem_source
  chart_mem_atlas x := mem_range_self x

/-- The original (0,0) stock sphere has a genuine half-atlas with empty
intrinsic boundary. -/
theorem stock_sphere_half_atlas :
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) SphereRepresentative,
      letI := C
      IsManifold (𝓡∂ 2) 0 SphereRepresentative ∧
        ModelWithCorners.boundary (I := 𝓡∂ 2) SphereRepresentative = ∅ := by
  let := stockSphereChartedSpace
  refine ⟨stockSphereChartedSpace, inferInstance, ?_⟩
  ext x
  have hPos : 0 < (stockSphereChart x x).val 0 := by
    change 0 < Real.exp ((chartAt (EuclideanSpace ℝ (Fin 2)) x x) 0)
    exact Real.exp_pos _
  have hZero : (chartAt (EuclideanHalfSpace 2) x x).val 0 ≠ 0 := ne_of_gt hPos
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm,
    mem_empty_iff_false, iff_false] using Ne.symm hZero

end WP.Topology.CanonicalOrientableBoundary


/-! The compact carrier charts for strict original side parameters. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

abbrev StockSideChoice (p b : ℕ) (v : Corner p b) :=
  {i : Bool // i = false ∨ mate p b v ≠ v}

abbrev StockSideStripParameters (p b : ℕ) (v : Corner p b) (a c : ℝ) :=
  StockSideChoice p b v × (Icc a c × unitInterval)

private def sideSubintervalTime {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1)
    (t : Icc a c) : unitInterval :=
  ⟨t.val, ha.trans t.property.1, t.property.2.trans hc⟩

private theorem sideSubintervalTime_off_endpoints {a c : ℝ} (ha : 0 < a) (hc : c < 1)
    (t : Icc a c) : sideSubintervalTime ha.le hc.le t ≠ 0 ∧ sideSubintervalTime ha.le hc.le t ≠ 1 := by
  constructor
  · intro h
    have he := congrArg Subtype.val h
    change t.val = 0 at he
    exact ((ha.trans_le t.property.1).ne') he
  · intro h
    have he := congrArg Subtype.val h
    change t.val = 1 at he
    exact (t.property.2.trans_lt hc).ne he

private def sideChoiceIndex (p b : ℕ) (v : Corner p b) (i : Bool) : Corner p b :=
  if i then mate p b v else v

private def sideChoiceTime (i : Bool) (s : unitInterval) : unitInterval :=
  if i then unitInterval.symm s else s

def stockSideStripProjection (p b : ℕ) (v : Corner p b) (a c : ℝ) (ha : 0 < a) (hc : c < 1) :
    C(StockSideStripParameters p b v a c, Quot (OrientableRel p b)) where
  toFun x := Quot.mk (OrientableRel p b) (sideCollarPoint p b (sideChoiceIndex p b v x.1.val)
    (sideChoiceTime x.1.val (sideSubintervalTime ha.le hc.le x.2.1)) x.2.2)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have hTime : Continuous (fun x : Icc a c × unitInterval =>
        sideSubintervalTime ha.le hc.le x.1) :=
      (continuous_subtype_val.comp continuous_fst).subtype_mk _
    have hTime' : Continuous (fun x : Icc a c × unitInterval =>
        sideChoiceTime i.val (sideSubintervalTime ha.le hc.le x.1)) := by
      by_cases hi : i.val = true
      · simpa [sideChoiceTime, hi, Function.comp_def] using unitInterval.continuous_symm.comp hTime
      · simpa [sideChoiceTime, hi] using hTime
    exact continuous_quot_mk.comp ((continuous_sideCollarPoint p b
      (sideChoiceIndex p b v i.val)).comp (hTime'.prodMk continuous_snd))

def stockSideStripCoordinates (p b : ℕ) (v : Corner p b) (a c : ℝ) :
    C(StockSideStripParameters p b v a c, ℝ × ℝ) where
  toFun x := (x.2.1.val, if x.1.val then -x.2.2.val else x.2.2.val)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    have hS : Continuous (fun x : Icc a c × unitInterval => x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hD : Continuous (fun x : Icc a c × unitInterval => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    by_cases hi : i.val = true
    · simpa [hi] using hS.prodMk hD.neg
    · simpa [hi] using hS.prodMk hD

private theorem depth_same_iff (d e : unitInterval) : d.val = e.val ↔ d = e :=
  Subtype.ext_iff.symm

private theorem depth_neg_eq_iff (d e : unitInterval) : -d.val = e.val ↔ d = 0 ∧ e = 0 := by
  constructor
  · intro h
    have hd : d.val = 0 := by linarith [d.property.1, e.property.1, h]
    have he : e.val = 0 := by linarith [hd, h]
    exact ⟨Subtype.ext hd, Subtype.ext he⟩
  · rintro ⟨rfl, rfl⟩
    change -(0 : ℝ) = 0
    exact neg_zero

/-- The side-strip coordinates have exactly the original projection fibers:
the two strips of a genuine pair identify only their common depth-zero seam. -/
theorem stockSideStripCoordinates_exact_fiber (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (a c : ℝ) (ha : 0 < a) (hc : c < 1)
    (x y : StockSideStripParameters p b v a c) :
    stockSideStripProjection p b v a c ha hc x = stockSideStripProjection p b v a c ha hc y ↔
      stockSideStripCoordinates p b v a c x = stockSideStripCoordinates p b v a c y := by
  rcases x with ⟨⟨i, hi⟩, s, d⟩
  rcases y with ⟨⟨j, hj⟩, t, e⟩
  let S := sideSubintervalTime ha.le hc.le s
  let T := sideSubintervalTime ha.le hc.le t
  have hS := sideSubintervalTime_off_endpoints ha hc s
  have hS' := symm_off_endpoints S hS.1 hS.2
  have hT : S = T ↔ s.val = t.val := Subtype.ext_iff
  have hT' : T = S ↔ s.val = t.val := eq_comm.trans hT
  have hSymm (u w : unitInterval) : unitInterval.symm u = unitInterval.symm w ↔ u = w :=
    ⟨fun h => by simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm h, congrArg unitInterval.symm⟩
  cases i <;> cases j
  · change (Quot.mk (OrientableRel p b) (sideCollarPoint p b v S d) =
        Quot.mk (OrientableRel p b) (sideCollarPoint p b v T e)) ↔
      (s.val, d.val) = (t.val, e.val)
    rw [stockSideCollar_quotient_fiber p b hvalid v v S T d e hS.1 hS.2, Prod.mk.injEq, depth_same_iff]
    constructor
    · rintro ⟨hde, ⟨_, hst⟩ | ⟨_, hn, hv, _⟩⟩
      · exact ⟨hT.mp hst, hde⟩
      · exact False.elim (hn hv.symm)
    · rintro ⟨hst, hde⟩
      exact ⟨hde, Or.inl ⟨rfl, hT.mpr hst⟩⟩
  · have hNe : mate p b v ≠ v := hj.resolve_left (by decide)
    change (Quot.mk (OrientableRel p b) (sideCollarPoint p b v S d) =
        Quot.mk (OrientableRel p b) (sideCollarPoint p b (mate p b v) (unitInterval.symm T) e)) ↔
      (s.val, d.val) = (t.val, -e.val)
    rw [stockSideCollar_quotient_fiber p b hvalid v (mate p b v) S _ d e hS.1 hS.2, Prod.mk.injEq]
    have hOpp : d.val = -e.val ↔ d = 0 ∧ e = 0 :=
      eq_comm.trans ((depth_neg_eq_iff e d).trans and_comm)
    rw [hOpp]
    constructor
    · rintro ⟨rfl, ⟨h, _⟩ | ⟨hd, _, _, hst⟩⟩
      · exact False.elim (hNe h.symm)
      · exact ⟨hT'.mp ((hSymm T S).mp hst), hd, hd⟩
    · rintro ⟨hst, rfl, rfl⟩
      exact ⟨rfl, Or.inr ⟨rfl, hNe, rfl, (hSymm T S).mpr (hT'.mpr hst)⟩⟩
  · have hNe : mate p b v ≠ v := hi.resolve_left (by decide)
    change (Quot.mk (OrientableRel p b) (sideCollarPoint p b (mate p b v) (unitInterval.symm S) d) =
        Quot.mk (OrientableRel p b) (sideCollarPoint p b v T e)) ↔
      (s.val, -d.val) = (t.val, e.val)
    rw [stockSideCollar_quotient_fiber p b hvalid (mate p b v) v _ T d e hS'.1 hS'.2, Prod.mk.injEq]
    rw [depth_neg_eq_iff, mate_involutive]
    rw [unitInterval.symm_symm]
    constructor
    · rintro ⟨rfl, ⟨h, _⟩ | ⟨hd, _, _, hst⟩⟩
      · exact False.elim (hNe h)
      · exact ⟨hT'.mp hst, hd, hd⟩
    · rintro ⟨hst, rfl, rfl⟩
      exact ⟨rfl, Or.inr ⟨rfl, Ne.symm hNe, rfl, hT'.mpr hst⟩⟩
  · have hNe : mate p b v ≠ v := hi.resolve_left (by decide)
    change (Quot.mk (OrientableRel p b) (sideCollarPoint p b (mate p b v) (unitInterval.symm S) d) =
        Quot.mk (OrientableRel p b) (sideCollarPoint p b (mate p b v) (unitInterval.symm T) e)) ↔
      (s.val, -d.val) = (t.val, -e.val)
    rw [stockSideCollar_quotient_fiber p b hvalid (mate p b v) (mate p b v) _ _ d e hS'.1 hS'.2,
      Prod.mk.injEq, neg_inj, depth_same_iff, mate_involutive]
    constructor
    · rintro ⟨hde, ⟨_, hst⟩ | ⟨_, _, h, _⟩⟩
      · exact ⟨hT.mp ((hSymm S T).mp hst), hde⟩
      · exact False.elim (hNe h)
    · rintro ⟨hst, hde⟩
      exact ⟨hde, Or.inl ⟨rfl, (hSymm S T).mpr (hT.mpr hst)⟩⟩

/-- An actual compact side carrier has the signed rectangle coordinates. -/
theorem exists_stockSide_compactStripHomeomorph (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (a c : ℝ) (ha : 0 < a) (hc : c < 1) :
    ∃ (e : range (stockSideStripProjection p b v a c ha hc) ≃ₜ
        range (stockSideStripCoordinates p b v a c)),
      ∀ x, (e ⟨stockSideStripProjection p b v a c ha hc x, mem_range_self x⟩).val =
        stockSideStripCoordinates p b v a c x := by
  let : T2Space (Quot (OrientableRel p b)) := orientable_quotient_t2 p b hvalid
  exact exists_compactParametrizationHomeomorph (stockSideStripProjection p b v a c ha hc)
    (stockSideStripCoordinates p b v a c) (stockSideStripCoordinates_exact_fiber p b hvalid v a c ha hc)

end WP.Topology.CanonicalOrientableBoundary


/-! The actual strict-side compact carrier is a neighborhood in the stock quotient. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

/-- Signed side coordinates fill the unreversed original side parameter
interval and either one inward strip or the two paired inward strips. -/
theorem stockSideStripCoordinates_range (p b : ℕ) (v : Corner p b) (a c : ℝ) :
    range (stockSideStripCoordinates p b v a c) =
      Icc a c ×ˢ (if mate p b v = v then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 1) := by
  classical
  ext z
  constructor
  · rintro ⟨⟨⟨i, hi⟩, s, d⟩, rfl⟩
    cases i
    · refine ⟨s.property, ?_⟩
      change d.val ∈ if mate p b v = v then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 1
      split
      · exact d.property
      · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans d.property.1, d.property.2⟩
    · have hNe : mate p b v ≠ v := hi.resolve_left (by decide)
      refine ⟨s.property, ?_⟩
      change -d.val ∈ if mate p b v = v then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 1
      rw [ite_eq_right hNe]
      exact ⟨by linarith [d.property.2], by linarith [d.property.1]⟩
  · rintro ⟨h₁, h₂⟩
    let s : Icc a c := ⟨z.1, h₁⟩
    by_cases hz : 0 ≤ z.2
    · have hTop : z.2 ≤ 1 := by
        split at h₂ <;> exact h₂.2
      exact ⟨⟨⟨false, Or.inl rfl⟩, s, ⟨z.2, hz, hTop⟩⟩, Prod.ext rfl rfl⟩
    · have hNe : mate p b v ≠ v := by
        intro he
        rw [ite_eq_left he] at h₂
        exact hz h₂.1
      rw [ite_eq_right hNe] at h₂
      have hBot : -z.2 ≤ 1 := by linarith [h₂.1]
      refine ⟨⟨⟨true, Or.inr hNe⟩, s, ⟨-z.2, by linarith only [le_of_not_ge hz], hBot⟩⟩, ?_⟩
      exact Prod.ext rfl (neg_neg _)

/-- The signed rectangle carrier includes an open neighborhood of the
original image of every strict side point. -/
theorem exists_open_subset_stockSide_carrier (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (s : unitInterval) (a c : ℝ) (ha : 0 < a) (hac : a < s.val)
    (hsc : s.val < c) (hc : c < 1) :
    ∃ U : Set (Quot (OrientableRel p b)), IsOpen U ∧
      Quot.mk (OrientableRel p b) ((matching p b).arc v s) ∈ U ∧
      U ⊆ range (stockSideStripProjection p b v a c ha hc) := by
  classical
  let : T2Space (Quot (OrientableRel p b)) := orientable_quotient_t2 p b hvalid
  let q := Quot.mk (OrientableRel p b)
  let K := range (stockSideStripProjection p b v a c ha hc)
  have hq : IsClosedMap q := continuous_quot_mk.isClosedMap
  have hs₀ : s ≠ 0 := fun he => (ha.trans hac).ne' (congrArg Subtype.val he)
  have hs₁ : s ≠ 1 := fun he => (hsc.trans hc).ne (congrArg Subtype.val he)
  obtain ⟨U₀, hU₀, hsU₀, hParam₀⟩ := exists_stockSideCollar_open_neighborhood p b
    v s a c ha.le hac hsc hc.le
  obtain ⟨U₁, hU₁, hsU₁, hParam₁⟩ := exists_stockSideCollar_open_neighborhood p b
    (mate p b v) (unitInterval.symm s) (1 - c) (1 - a)
    (by linarith) (by change 1 - c < 1 - s.val; linarith only [hsc])
    (by change 1 - s.val < 1 - a; linarith only [hac]) (by linarith)
  let O := U₀ ∪ (if mate p b v = v then ∅ else U₁)
  have hRest : IsOpen (if mate p b v = v then (∅ : Set Complex.ClosedUnitDisc) else U₁) := by
    by_cases he : mate p b v = v
    · simpa only [ite_eq_left he] using (isOpen_empty : IsOpen (∅ : Set Complex.ClosedUnitDisc))
    · simpa only [ite_eq_right he] using hU₁
  have hO : IsOpen O := hU₀.union hRest
  have hFiber {w : Complex.ClosedUnitDisc} (hw : q w = q ((matching p b).arc v s)) : w ∈ O := by
    rcases (stockArc_interior_quotient_fiber p b hvalid v s hs₀ hs₁ w).mp hw.symm with h | ⟨hv, h⟩
    · exact Or.inl (h.symm ▸ hsU₀)
    · exact Or.inr (by rw [ite_eq_right hv, h]; exact hsU₁)
  have hImage {w : Complex.ClosedUnitDisc} (hw : w ∈ O) : q w ∈ K := by
    rcases hw with h | h
    · obtain ⟨t, d, ht, rfl⟩ := hParam₀ w h
      let x : StockSideStripParameters p b v a c := ⟨⟨false, Or.inl rfl⟩, ⟨t.val, ht⟩, d⟩
      exact ⟨x, rfl⟩
    · have hNe : mate p b v ≠ v := by
        intro he
        rw [ite_eq_left he] at h
        exact h
      rw [ite_eq_right hNe] at h
      obtain ⟨t, d, ht, rfl⟩ := hParam₁ w h
      have hT : (unitInterval.symm t).val ∈ Icc a c := by
        change 1 - t.val ∈ Icc a c
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      let x : StockSideStripParameters p b v a c :=
        ⟨⟨true, Or.inr hNe⟩, ⟨(unitInterval.symm t).val, hT⟩, d⟩
      refine ⟨x, ?_⟩
      change q (sideCollarPoint p b (mate p b v) (unitInterval.symm (unitInterval.symm t)) d) = _
      rw [unitInterval.symm_symm]
  let U := (q '' Oᶜ)ᶜ
  refine ⟨U, (hq _ hO.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨w, hw, he⟩
    exact hw (hFiber he)
  · intro x hx
    induction x using Quot.ind with
    | mk w =>
      apply hImage
      by_contra hw
      exact hx ⟨w, hw, rfl⟩

end WP.Topology.CanonicalOrientableBoundary


/-! The original side interiors have actual open charts with their exact
normal-coordinate zero set. -/

noncomputable section
set_option autoImplicit false

open Set _root_.Topology
open scoped Manifold

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

private theorem stockSideStripProjection_free_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (a c : ℝ) (ha : 0 < a) (hc : c < 1) (x : StockSideStripParameters p b v a c) :
    stockSideStripProjection p b v a c ha hc x ∈ freeSideSet p b ↔
      (stockSideStripCoordinates p b v a c x).2 = 0 ∧ mate p b v = v := by
  rcases x with ⟨⟨i, hi⟩, s, d⟩
  let S : unitInterval := ⟨s.val, ha.le.trans s.property.1, s.property.2.trans hc.le⟩
  have hs₀ : S ≠ 0 := fun h => (ha.trans_le s.property.1).ne' (congrArg Subtype.val h)
  have hs₁ : S ≠ 1 := fun h => (s.property.2.trans_lt hc).ne (congrArg Subtype.val h)
  cases i
  · change Quot.mk (OrientableRel p b) (sideCollarPoint p b v S d) ∈ freeSideSet p b ↔
      d.val = 0 ∧ mate p b v = v
    rw [stockSideCollar_mem_freeSideSet_iff p b hvalid v S d hs₀ hs₁]
    exact and_congr_left (fun _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)
  · have hNe : mate p b v ≠ v := hi.resolve_left (by decide)
    have hS := symm_off_endpoints S hs₀ hs₁
    change Quot.mk (OrientableRel p b) (sideCollarPoint p b (mate p b v) (unitInterval.symm S) d) ∈
      freeSideSet p b ↔ -d.val = 0 ∧ mate p b v = v
    rw [stockSideCollar_mem_freeSideSet_iff p b hvalid _ _ _ hS.1 hS.2, mate_involutive]
    simp [hNe, Ne.symm hNe]

private def stockInteriorPairCoordinate (z : ℝ × ℝ) : EuclideanHalfSpace 2 :=
  stockPositiveHalfSpace (stockEuclideanTwoProduct.symm z)

private theorem stockInteriorPairCoordinate_isOpenEmbedding : IsOpenEmbedding stockInteriorPairCoordinate :=
  stockPositiveHalfSpace_isOpenEmbedding.comp stockEuclideanTwoProduct.symm.isOpenEmbedding

/-- Every strict original side point admits an open chart in the true
model half-plane, with the original free subset as its zero-normal locus. -/
theorem exists_stockSide_openHalfChart (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) (s : unitInterval) (h₀ : 0 < s.val) (h₁ : s.val < 1) :
    ∃ e : OpenPartialHomeomorph (Quot (OrientableRel p b)) (EuclideanHalfSpace 2),
      Quot.mk (OrientableRel p b) ((matching p b).arc v s) ∈ e.source ∧
      ∀ x ∈ e.source, (e x).val 0 = 0 ↔ x ∈ freeSideSet p b := by
  classical
  let a : ℝ := s.val / 2
  let c : ℝ := (1 + s.val) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hA : a < s.val := by dsimp [a]; linarith
  have hC : s.val < c := by dsimp [c]; linarith
  have hc : c < 1 := by dsimp [c]; linarith
  let q := stockSideStripProjection p b v a c ha hc
  let F := stockSideStripCoordinates p b v a c
  let x : StockSideStripParameters p b v a c := ⟨⟨false, Or.inl rfl⟩, ⟨s.val, hA.le, hC.le⟩, 0⟩
  let y : range q := ⟨q x, mem_range_self x⟩
  have hx : y.val = Quot.mk (OrientableRel p b) ((matching p b).arc v s) := by
    change Quot.mk (OrientableRel p b) (sideCollarPoint p b v s 0) = _
    rw [sideCollarPoint_zero]
  obtain ⟨U, hU, hMem, hUK⟩ := exists_open_subset_stockSide_carrier p b hvalid v s a c ha hA hC hc
  obtain ⟨e, he⟩ := exists_stockSide_compactStripHomeomorph p b hvalid v a c ha hc
  have hCenter : (e y).val = (s.val, 0) := he x
  have hMore (w : range q) : (e w).val.2 = 0 ∧ mate p b v = v ↔ w.val ∈ freeSideSet p b := by
    rcases w with ⟨z, ⟨w, rfl⟩⟩
    have h := congrArg Prod.snd (he w)
    change (e ⟨q w, mem_range_self w⟩).val.2 = 0 ∧ mate p b v = v ↔ _
    rw [h]
    exact (stockSideStripProjection_free_iff p b hvalid v a c ha hc w).symm
  by_cases hv : mate p b v = v
  · let L : Set (ℝ × Ici (0 : ℝ)) := {w | w.1 ∈ Icc a c ∧ w.2.val ≤ 1}
    have hRange : range F = Icc a c ×ˢ Icc (0 : ℝ) 1 := by
      dsimp [F]
      rw [stockSideStripCoordinates_range, ite_eq_left hv]
    let f : range F ≃ₜ L := {
      toFun := fun w => by
        have hw : w.val ∈ Icc a c ×ˢ Icc (0 : ℝ) 1 := by rw [← hRange]; exact w.property
        exact ⟨(w.val.1, ⟨w.val.2, hw.2.1⟩), hw.1, hw.2.2⟩
      invFun := fun w => by
        refine ⟨(w.val.1, w.val.2.val), ?_⟩
        rw [hRange]
        exact ⟨w.property.1, w.val.2.property, w.property.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
    let W : Set (ℝ × Ici (0 : ℝ)) := Ioo a c ×ˢ {w | w.val < 1}
    have hW : IsOpen W := isOpen_Ioo.prod (isOpen_lt continuous_subtype_val continuous_const)
    have hWL : W ⊆ L := fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩
    obtain ⟨b₀, hb₀, hCoord⟩ := exists_openChart_of_carrier_homeomorph (e.trans f)
      hU hW hUK hWL y (hx.symm ▸ hMem) (by
        have hRe := congrArg Prod.fst hCenter
        have hIm := congrArg Prod.snd hCenter
        change (e y).val.1 ∈ Ioo a c ∧ (e y).val.2 < 1
        rw [hRe, hIm]
        exact ⟨⟨hA, hC⟩, zero_lt_one⟩)
    let h := b₀.trans stockNormalFirstProduct.toOpenPartialHomeomorph
    refine ⟨h, ?_, ?_⟩
    · rw [← hx]
      exact ⟨hb₀, mem_univ _⟩
    · intro z hz
      obtain ⟨hzK, hzCoord⟩ := hCoord z hz.1
      change (b₀ z).2.val = 0 ↔ z ∈ freeSideSet p b
      rw [hzCoord]
      exact (and_iff_left hv).symm.trans (hMore ⟨z, hzK⟩)
  · let W : Set (ℝ × ℝ) := Ioo a c ×ˢ Ioo (-1 : ℝ) 1
    have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
    have hWL : W ⊆ range F := by
      dsimp [F]
      rw [stockSideStripCoordinates_range, ite_eq_right hv]
      exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    obtain ⟨b₀, hb₀, hCoord⟩ := exists_openChart_of_carrier_homeomorph e hU hW hUK hWL
      y (hx.symm ▸ hMem) (by rw [hCenter]; exact ⟨⟨hA, hC⟩, by norm_num⟩)
    let h := b₀.trans (stockInteriorPairCoordinate_isOpenEmbedding.toOpenPartialHomeomorph stockInteriorPairCoordinate)
    refine ⟨h, ?_, ?_⟩
    · rw [← hx]
      exact ⟨hb₀, mem_univ _⟩
    · intro z hz
      obtain ⟨hzK, _⟩ := hCoord z hz.1
      have hz' : z ∉ freeSideSet p b := fun hFree => hv ((hMore ⟨z, hzK⟩).mpr hFree).2
      have hPos : 0 < (h z).val 0 := by
        change 0 < Real.exp ((b₀ z).2)
        exact Real.exp_pos _
      exact iff_of_false hPos.ne' hz'

end WP.Topology.CanonicalOrientableBoundary


/-! The actual nonempty orientable stock quotient has a true half-atlas
whose intrinsic boundary is exactly the original free-side subset. -/

noncomputable section
set_option autoImplicit false

open Set Metric _root_.Topology
open scoped Manifold

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.NormalForm
open WP.Topology.PartialMatchingClassification

private def stockComplexEuclidean : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  Complex.equivRealProdCLM.toHomeomorph.trans stockEuclideanTwoProduct.symm

private def stockComplexPositiveHalfSpace (z : ℂ) : EuclideanHalfSpace 2 :=
  stockPositiveHalfSpace (stockComplexEuclidean z)

private theorem stockComplexPositiveHalfSpace_isOpenEmbedding :
    IsOpenEmbedding stockComplexPositiveHalfSpace :=
  stockPositiveHalfSpace_isOpenEmbedding.comp stockComplexEuclidean.isOpenEmbedding

private def stockComplexHalfPlaneModel : StockComplexHalfPlane ≃ₜ EuclideanHalfSpace 2 :=
  stockComplexEuclidean.subtype (fun _ => Iff.rfl)

private theorem exists_stockHalfChart_of_complexChart (p b : ℕ) {x : Quot (OrientableRel p b)}
    (e : OpenPartialHomeomorph (Quot (OrientableRel p b)) ℂ) (hx : x ∈ e.source)
    (hAway : ∀ y ∈ e.source, y ∉ freeSideSet p b) :
    ∃ d : OpenPartialHomeomorph (Quot (OrientableRel p b)) (EuclideanHalfSpace 2),
      x ∈ d.source ∧ ∀ y ∈ d.source, (d y).val 0 = 0 ↔ y ∈ freeSideSet p b := by
  let d := e.trans (stockComplexPositiveHalfSpace_isOpenEmbedding.toOpenPartialHomeomorph stockComplexPositiveHalfSpace)
  refine ⟨d, ⟨hx, mem_univ _⟩, ?_⟩
  intro y hy
  have hPos : 0 < (d y).val 0 := by
    change 0 < Real.exp ((e y).im)
    exact Real.exp_pos _
  exact iff_of_false hPos.ne' (hAway y hy.1)

private theorem exists_stockVertex_openHalfChart (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v : Corner p b) :
    ∃ e : OpenPartialHomeomorph (Quot (OrientableRel p b)) (EuclideanHalfSpace 2),
      cornerPoint p b v ∈ e.source ∧ ∀ x ∈ e.source, (e x).val 0 = 0 ↔ x ∈ freeSideSet p b := by
  cases hLabel : label p b v with
  | none =>
    have hv : cornerPoint p b v = cornerPoint p b (base p b hvalid) :=
      (cornerPoint_eq_iff p b hvalid _ _).mpr (hLabel.trans (label_base p b hvalid).symm)
    rw [hv]
    obtain ⟨c, hc, _, hAway⟩ := exists_closedVertex_complexChart p b hvalid
    exact exists_stockHalfChart_of_complexChart p b c hc hAway
  | some j =>
    have hv : cornerPoint p b v = cornerPoint p b (B p b j 1) :=
      (cornerPoint_eq_iff p b hvalid _ _).mpr (by rw [hLabel, label_B]; rfl)
    obtain ⟨c, hc, _, hMark⟩ := exists_boundaryVertex_halfPlaneChart p b hvalid j
    rw [hv]
    refine ⟨c.trans stockComplexHalfPlaneModel.toOpenPartialHomeomorph,
      ⟨hc, mem_univ _⟩, ?_⟩
    intro x hx
    change (c x).val.im = 0 ↔ x ∈ freeSideSet p b
    exact (hMark x hx.1).symm

/-- Exact half-chart coverage on the literal quotient of the nonempty
original stock polygon. -/
theorem exists_stockOrientable_openHalfChart (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (x : Quot (OrientableRel p b)) :
    ∃ e : OpenPartialHomeomorph (Quot (OrientableRel p b)) (EuclideanHalfSpace 2),
      x ∈ e.source ∧ ∀ y ∈ e.source, (e y).val 0 = 0 ↔ y ∈ freeSideSet p b := by
  induction x using Quot.ind with
  | mk z =>
    by_cases hz : ‖z.val‖ < 1
    · obtain ⟨c, hc, hAway⟩ := exists_stockInterior_complexChart p b hvalid z hz
      exact exists_stockHalfChart_of_complexChart p b c hc hAway
    · have hz' : ‖z.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.property) (le_of_not_gt hz)
      obtain ⟨v, s, rfl⟩ := exists_stock_arc_of_norm_one p b hvalid z hz'
      by_cases h0 : s = 0
      · subst s
        exact exists_stockVertex_openHalfChart p b hvalid v
      by_cases h1 : s = 1
      · subst s
        rw [arc_join, ← next_eq_finRotate]
        exact exists_stockVertex_openHalfChart p b hvalid (next v)
      have hLow : 0 < s.val := lt_of_le_of_ne s.property.1
        (fun h => h0 (Subtype.ext h.symm))
      have hHigh : s.val < 1 := lt_of_le_of_ne s.property.2
        (fun h => h1 (Subtype.ext h))
      exact exists_stockSide_openHalfChart p b hvalid v s hLow hHigh

@[instance_reducible]
def stockOrientableChartedSpace (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ChartedSpace (EuclideanHalfSpace 2) (Quot (OrientableRel p b)) where
  atlas := {e | ∀ x ∈ e.source, (e x).val 0 = 0 ↔ x ∈ freeSideSet p b}
  chartAt x := (exists_stockOrientable_openHalfChart p b hvalid x).choose
  mem_chart_source x := (exists_stockOrientable_openHalfChart p b hvalid x).choose_spec.1
  chart_mem_atlas x := (exists_stockOrientable_openHalfChart p b hvalid x).choose_spec.2

/-- The original non-spherical stock model carries a C0 half-atlas and
its exact intrinsic boundary is the original free-side locus. -/
theorem stock_orientable_half_atlas (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) (Quot (OrientableRel p b)),
      letI := C
      IsManifold (𝓡∂ 2) 0 (Quot (OrientableRel p b)) ∧
        ModelWithCorners.boundary (I := 𝓡∂ 2) (Quot (OrientableRel p b)) = freeSideSet p b := by
  let := stockOrientableChartedSpace p b hvalid
  refine ⟨stockOrientableChartedSpace p b hvalid, inferInstance, ?_⟩
  ext x
  have hc : (chartAt (EuclideanHalfSpace 2) x x).val 0 = 0 ↔ x ∈ freeSideSet p b :=
    (chart_mem_atlas (EuclideanHalfSpace 2) x : ∀ y ∈ (chartAt (EuclideanHalfSpace 2) x).source,
      (chartAt (EuclideanHalfSpace 2) x y).val 0 = 0 ↔ y ∈ freeSideSet p b)
      x (mem_chart_source _ x)
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using hc

end WP.Topology.CanonicalOrientableBoundary
