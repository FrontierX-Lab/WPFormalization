import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact

/-! Joint continuity of the actual finite lifetime and cyclic label costs
in the compact-open contour topology and both physical contour times. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace WP.V5.Brownian.TangentCoding

private theorem image_affine_Icc_unit (a b : ℝ) (hab : a ≤ b) :
    (fun u : ℝ => a + (b - a) * u) '' Icc 0 1 = Icc a b := by
  ext x
  constructor
  · rintro ⟨u,⟨h₀,h₁⟩,rfl⟩
    refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) h₀),?_⟩
    calc
      _ ≤ a + (b - a) * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab))
      _ = _ := by ring
  · rintro ⟨ha,hb⟩
    rcases hab.eq_or_lt with rfl | h
    · have hx := le_antisymm hb ha
      exact ⟨0,by simp,by simp [hx]⟩
    · let u := (x - a) / (b - a)
      have hd : 0 < b - a := sub_pos.mpr h
      refine ⟨u,⟨div_nonneg (sub_nonneg.mpr ha) hd.le,?_⟩,?_⟩
      · apply (div_le_iff₀ hd).mpr
        linarith
      · dsimp [u]
        field_simp
        ring

private theorem continuous_sInf_path_interval {P : Type*} [TopologicalSpace P]
    (z : P → C(ℝ,ℝ)) (a b : P → ℝ) (hz : Continuous z)
    (ha : Continuous a) (hb : Continuous b) (hab : ∀ p, a p ≤ b p) :
    Continuous (fun p => sInf ((z p) '' Icc (a p) (b p))) := by
  let f (p : P) (u : ℝ) := z p (a p + (b p - a p) * u)
  have hf : Continuous (fun p : P × ℝ => f p.1 p.2) := by
    dsimp [f]
    fun_prop
  have he (p : P) : f p '' Icc 0 1 = z p '' Icc (a p) (b p) := by
    rw [← image_affine_Icc_unit (a p) (b p) (hab p), image_image]
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuous_sInf (f := f) hf
  simpa only [he] using hc

private theorem csInf_compact_union {U V : Set ℝ} (hU : IsCompact U) (hV : IsCompact V)
    (hu : U.Nonempty) (hv : V.Nonempty) : sInf (U ∪ V) = min (sInf U) (sInf V) := by
  have hB := (hU.union hV).bddBelow
  apply le_antisymm
  · exact le_min (csInf_le_csInf hB hu subset_union_left) (csInf_le_csInf hB hv subset_union_right)
  · apply le_csInf (hu.mono subset_union_left)
    intro x hx
    rcases hx with hx | hx
    · exact (min_le_left _ _).trans (csInf_le hU.bddBelow hx)
    · exact (min_le_right _ _).trans (csInf_le hV.bddBelow hx)

private theorem continuous_sInf_path_uIcc {P : Type*} [TopologicalSpace P]
    (z : P → C(ℝ,ℝ)) (a b : P → ℝ) (hz : Continuous z)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => sInf ((z p) '' uIcc (a p) (b p))) :=
  continuous_sInf_path_interval z (fun p => min (a p) (b p)) (fun p => max (a p) (b p))
    hz (ha.min hb) (ha.max hb) (fun _ => (min_le_left _ _).trans (le_max_left _ _))

theorem continuous_finiteLifetimeCovariance :
    Continuous (fun p : C(ℝ,ℝ) × (ℝ × ℝ) => finiteLifetimeCovariance p.1 p.2.1 p.2.2) :=
  continuous_sInf_path_uIcc (Prod.fst : C(ℝ,ℝ) × (ℝ × ℝ) → C(ℝ,ℝ)) (fun p => p.2.1) (fun p => p.2.2)
    continuous_fst continuous_snd.fst continuous_snd.snd

/-- The squared tree equivalence test is a closed equality on the exact
finite contour parameter space, including both marked endpoints. -/
theorem isClosed_finiteTreeSame (T : ℝ) :
    IsClosed {p : C(ℝ,ℝ) × (Icc 0 T × Icc 0 T) | finiteTreeSame T p.1 p.2.1 p.2.2} := by
  have hCov := continuous_finiteLifetimeCovariance.comp
    (show Continuous (fun p : C(ℝ,ℝ) × (Icc 0 T × Icc 0 T) =>
      (p.1, (p.2.1 : ℝ), (p.2.2 : ℝ))) by fun_prop)
  change IsClosed {p : C(ℝ,ℝ) × (Icc 0 T × Icc 0 T) |
    p.1 p.2.1 + p.1 p.2.2 - 2 * finiteLifetimeCovariance p.1 p.2.1 p.2.2 = 0}
  exact isClosed_eq (by fun_prop) continuous_const

/-- The cost through the better of the original two cyclic arcs is jointly
continuous in the continuous label path and both marked times. -/
theorem continuous_circleLabelCost (T : ℝ) :
    Continuous (fun p : C(ℝ,ℝ) × (Icc 0 T × Icc 0 T) => circleLabelCost T p.1 p.2.1 p.2.2) := by
  let P := C(ℝ,ℝ) × (Icc 0 T × Icc 0 T)
  let s : P → ℝ := fun p => p.2.1
  let t : P → ℝ := fun p => p.2.2
  have hs : Continuous s := by dsimp [s]; fun_prop
  have ht : Continuous t := by dsimp [t]; fun_prop
  have hi := continuous_sInf_path_uIcc (Prod.fst : P → C(ℝ,ℝ)) s t continuous_fst hs ht
  have hl := continuous_sInf_path_interval (Prod.fst : P → C(ℝ,ℝ)) (fun _ => 0) (fun p => min (s p) (t p))
    continuous_fst continuous_const (hs.min ht) (fun p => le_min p.2.1.property.1 p.2.2.property.1)
  have hr := continuous_sInf_path_interval (Prod.fst : P → C(ℝ,ℝ)) (fun p => max (s p) (t p)) (fun _ => T)
    continuous_fst (hs.max ht) continuous_const (fun p => max_le p.2.1.property.2 p.2.2.property.2)
  have ho : Continuous (fun p : P => sInf (p.1 '' (Icc 0 (min (s p) (t p)) ∪ Icc (max (s p) (t p)) T))) := by
    apply (hl.min hr).congr
    intro p
    rw [image_union, csInf_compact_union]
    · exact (isCompact_Icc.image p.1.continuous)
    · exact (isCompact_Icc.image p.1.continuous)
    · exact (nonempty_Icc.mpr (le_min p.2.1.property.1 p.2.2.property.1)).image _
    · exact (nonempty_Icc.mpr (max_le p.2.1.property.2 p.2.2.property.2)).image _
  have hMax : Continuous (fun p : P => max (sInf (p.1 '' uIcc (s p) (t p)))
      (sInf (p.1 '' (Icc 0 (min (s p) (t p)) ∪ Icc (max (s p) (t p)) T)))) := hi.max ho
  change Continuous (fun p : P => p.1 (s p) + p.1 (t p) - 2 * max (sInf (p.1 '' uIcc (s p) (t p)))
    (sInf (p.1 '' (Icc 0 (min (s p) (t p)) ∪ Icc (max (s p) (t p)) T))))
  let eval : C(ℝ,ℝ) × ℝ → ℝ := fun q => q.1 q.2
  have hev : Continuous eval := by dsimp [eval]; fun_prop
  have hLeft := hev.comp ((continuous_fst : Continuous (Prod.fst : P → C(ℝ,ℝ))).prodMk hs)
  have hRight := hev.comp ((continuous_fst : Continuous (Prod.fst : P → C(ℝ,ℝ))).prodMk ht)
  exact (hLeft.add hRight).sub (continuous_const.mul hMax)

end WP.V5.Brownian.TangentCoding
