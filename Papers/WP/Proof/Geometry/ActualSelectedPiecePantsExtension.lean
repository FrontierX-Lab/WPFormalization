import Papers.WP.Proof.Geometry.ActualSelectedPieceBoundedOriginalCuff
import Papers.WP.Proof.Local.Targets.FNDomain

/-! Any genuine positive-dimensional cut component of a nonempty
original simple cut supplies its next bounded simple cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.V5.Local.Statements

/-- If a component of a nonempty original simple cut needs a pants
coordinate, it contains a new genuine simple cuff under the same area and
old-length budget. The bound is uniform over all selected components. -/
theorem exists_actual_selected_piece_pants_extension
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (hF : F.Nonempty)
    (hs : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (bound : ℝ) (hOld : ∀ c ∈ F, Classes.length Γ c ≤ bound)
    (hDim : 0 < pantsDimension (OriginalBD.borderedGeometry Γ F z hz hf hs hd).genus
      ((OriginalBD.borderedGeometry Γ F z hz hf hs hd).cusps +
        (OriginalBD.borderedGeometry Γ F z hz hf hs hd).boundaries)) :
    ∃ b : Classes.Primitive Γ, b ∉ F ∧
      Classes.length Γ b ≤ 4*((OrbitSurface.area Γ univ).toReal + bound) ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) ∧
      Classes.trace Γ b ⊆ ambientComponentImage Γ F z ∧
      ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c) := by
  let G := pieceGroup Γ F z
  let C := pieceDomain Γ F z
  let μ := OrbitSurface.area G (imageDomain G C)
  let Q := OriginalBD.borderedGeometry Γ F z hz hf hs hd
  have hMeasure : Q.surface.area univ = μ :=
    canonicalArea_univ G C (pieceDomain_invariant Γ F z) (pieceDomain_closed Γ F z)
  have hA := congrArg ENNReal.toReal (hMeasure.symm.trans Q.gauss_bonnet)
  rw [ENNReal.toReal_ofReal (by positivity)] at hA
  let goal := ∃ b : Classes.Primitive Γ, b ∉ F ∧
    Classes.length Γ b ≤ 4*(μ.toReal + bound) ∧
    InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
      (Ico 0 (Classes.length Γ b)) ∧
    Classes.trace Γ b ⊆ ambientComponentImage Γ F z ∧
    ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c)
  have hGoal : goal := by
    by_cases hEuler : 1 < Q.negativeEuler
    · have hE : (1 : ℝ) < Q.negativeEuler := by exact_mod_cast hEuler
      have hArea : 2 * Real.pi < μ.toReal := by nlinarith only [hA,hE,Real.pi_pos]
      exact exists_actual_selected_piece_new_simple_cuff_le_area_and_old_bound
        Γ F hs hd z hz hf hF hArea bound hOld
    · have hE := Q.euler_eq
      have hP := Q.euler_negative
      change 0 < pantsDimension Q.genus (Q.cusps + Q.boundaries) at hDim
      unfold pantsDimension at hDim
      have hGenus : Q.genus = 1 := by omega
      have hOne : Q.negativeEuler = 1 := by omega
      rw [hOne,Nat.cast_one,mul_one] at hA
      exact exists_actual_selected_torus_new_simple_cuff_le_area_and_old_bound
        Γ F hs hd z hz hf hF hA hGenus bound hOld
  obtain ⟨b,hb,hlen,hSimple,hInside,hAway⟩ := hGoal
  have hμ := ENNReal.toReal_mono hf (pieceDomain_area_le_ambient Γ F z hz)
  exact ⟨b,hb,hlen.trans (by linarith only [hμ]),hSimple,hInside,hAway⟩

end WP.Geometry.HyperbolicModel.FiniteCut
