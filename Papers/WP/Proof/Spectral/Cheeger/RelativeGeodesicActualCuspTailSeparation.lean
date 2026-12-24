import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Papers.WP.Proof.Geometry.CuspClassDeformations
import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.CompactHeight

/-! Select one deep physical support for finitely many original cusps
and avoid a prescribed compact subset of the original orbit surface. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspEscape

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem closure_cuspClassRegionAt_mono (c : ParabolicCuspClass Γ) {e E : ℝ}
    (he : e ≤ E) : closure (cuspClassRegionAt Γ e c) ⊆ closure (cuspClassRegionAt Γ E c) := by
  apply closure_mono
  rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans_le (mul_le_mul_of_nonneg_left he (by norm_num)), rfl⟩

theorem exists_actual_closed_cusp_tail_disjoint_compact (c : ParabolicCuspClass Γ)
    (e₀ : ℝ) (he₀ : 0 < e₀) (hSmall : e₀ < 1 / 4)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ e, 0 < e ∧ e ≤ e₀ ∧ Disjoint (closure (cuspClassRegionAt Γ e c)) K := by
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let L := cuspClassShift Γ c
  have hL : L ≠ 0 := cuspClassShift_ne_zero Γ c
  let hForm := cuspClassFrame_form Γ c
  let T := actualClosedTail Γ γ.val P L hForm e₀
  have hT : IsClosedEmbedding T :=
    actualClosedTail_isClosedEmbedding Γ γ.val γ.property P L hForm hL e₀ he₀ hSmall
  obtain ⟨b, hb, hAvoid⟩ := closed_strip_escapes_compact (cuspCutHeight L e₀) T hT K hK
  let a := |L| / (2 * Real.exp b)
  have ha : 0 < a := div_pos (abs_pos.mpr hL) (mul_pos (by norm_num) (Real.exp_pos b))
  let e := min e₀ (Real.arsinh a)
  have he : 0 < e := lt_min he₀ (Real.arsinh_pos_iff.mpr ha)
  have hSinh : Real.sinh e ≤ a := by
    calc
      Real.sinh e ≤ Real.sinh (Real.arsinh a) := Real.sinh_le_sinh.mpr (min_le_right _ _)
      _ = a := Real.sinh_arsinh a
  have hHeight : b ≤ cuspCutHeight L e := by
    have hD : 0 < 2 * Real.sinh e := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he)
    change b ≤ Real.log (|L| / (2 * Real.sinh e))
    apply (Real.le_log_iff_exp_le (div_pos (abs_pos.mpr hL) hD)).mpr
    apply (le_div_iff₀ hD).mpr
    have hS := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos b))).mp hSinh
    nlinarith only [hS]
  refine ⟨e, he, min_le_left _ _, ?_⟩
  rw [cuspClassRegionAt_representative,
    ← range_actualClosedTail Γ γ.val P L hForm hL e he]
  apply disjoint_left.mpr
  rintro _ ⟨⟨θ, h⟩, rfl⟩ hMem
  exact hAvoid (θ, ⟨h.val, hb.le.trans (hHeight.trans h.property)⟩)
    (hHeight.trans h.property) hMem

/-- A single physical depth serves all the given actual cusp classes. -/
theorem exists_actual_closed_cusp_tails_disjoint_compact {m : ℕ}
    (c : Fin m → ParabolicCuspClass Γ) (e₀ : ℝ) (he₀ : 0 < e₀) (hSmall : e₀ < 1 / 4)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) :
    ∃ e, 0 < e ∧ e ≤ e₀ ∧ ∀ j, Disjoint (closure (cuspClassRegionAt Γ e (c j))) K := by
  classical
  have hEach (j : Fin m) :=
    exists_actual_closed_cusp_tail_disjoint_compact Γ (c j) e₀ he₀ hSmall K hK
  choose E hE hBound hDis using hEach
  by_cases hm : m = 0
  · subst m
    exact ⟨e₀, he₀, le_rfl, fun j => j.elim0⟩
  · have hUniv : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let e := Finset.univ.inf' hUniv E
    have he : 0 < e := (Finset.lt_inf'_iff hUniv).mpr (fun j _ => hE j)
    have hBelow (j : Fin m) : e ≤ E j := Finset.inf'_le E (Finset.mem_univ j)
    refine ⟨e, he, (hBelow ⟨0, Nat.pos_of_ne_zero hm⟩).trans (hBound _), fun j => ?_⟩
    exact (hDis j).mono_left (closure_cuspClassRegionAt_mono Γ (c j) (hBelow j))

end WP.Spectral.RelativeGeodesic
