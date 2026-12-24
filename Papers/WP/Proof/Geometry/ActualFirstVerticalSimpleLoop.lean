import Papers.WP.Proof.Geometry.ActualFirstVerticalReturnGeometry
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic

/-! The segment bounded by the genuine first double point is a simple
loop on the original surface. Its actual lift records a nonidentity
deck element; a hyperbolic endpoint has primitive simple axis. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set HyperbolicModel HyperbolicModel.Axial HyperbolicModel.FreeLoops
open HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ))

theorem upperRay_injective {x : ℝ} {z : ℍ} (h : firstVerticalReturn Γ x z) :
    InjOn (OrbitSurface.projection Γ) {w : ℍ | w.re = x ∧ z.im < w.im} := by
  intro w hw u hu e
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ w u).mp e
  change a • w = u at ha
  rcases lt_trichotomy w.im u.im with hlt | heq | hlt
  · exact (hw.2.not_ge (h.2 w ⟨hw.1, a, by rw [ha]; exact hu.1, by rwa [ha]⟩)).elim
  · exact UpperHalfPlane.ext_re_im (hw.1.trans hu.1.symm) heq
  · have he : a⁻¹ • u = w := by rw [← ha, inv_smul_smul]
    exact (hu.2.not_ge (h.2 u ⟨hu.1, a⁻¹, by rw [he]; exact hw.1, by rwa [he]⟩)).elim

theorem firstVerticalReturn_unique {x : ℝ} {z w : ℍ} (hz : firstVerticalReturn Γ x z)
    (hw : firstVerticalReturn Γ x w) : z = w :=
  UpperHalfPlane.ext_re_im (hz.1.1.trans hw.1.1.symm) (le_antisymm (hw.2 z hz.1) (hz.2 w hw.1))

/-- Among the points above the first return, exactly one has the
specified projection at that return. -/
theorem firstVerticalReturn_twin {x : ℝ} {z : ℍ} (h : firstVerticalReturn Γ x z) :
    ∃! w : ℍ, w.re = x ∧ z.im < w.im ∧
      OrbitSurface.projection Γ w = OrbitSurface.projection Γ z := by
  obtain ⟨a, ha, hi⟩ := h.1.2
  refine ⟨a • z, ⟨ha, hi, OrbitSurface.projection_smul Γ a z⟩, ?_⟩
  intro w hw
  exact upperRay_injective Γ h ⟨hw.1, hw.2.1⟩ ⟨ha, hi⟩
    (hw.2.2.trans (OrbitSurface.projection_smul Γ a z).symm)

theorem firstVerticalReturn_simpleLoop {x : ℝ} {z : ℍ} (h : firstVerticalReturn Γ x z) :
    ∃ (F : C(unitInterval, ℍ)) (γ : Γ) (he : F 1 = (γ : SL(2, ℝ)) • F 0),
      F 1 = z ∧ z.im < (F 0).im ∧ γ ≠ 1 ∧
      (∀ t : unitInterval, (F t).re = x) ∧
      (SubgroupLoops.projectedLoop Γ F γ he).Simple := by
  obtain ⟨w, ⟨hw, hi, hp⟩, _⟩ := firstVerticalReturn_twin Γ h
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hp
  let d := w.im - z.im
  have hd : 0 < d := sub_pos.mpr hi
  let y (t : unitInterval) := z.im + (1 - (t : ℝ)) * d
  have hy (t : unitInterval) : 0 < y t :=
    add_pos_of_pos_of_nonneg z.im_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hd.le)
  let F : C(unitInterval, ℍ) := ⟨fun t => verticalPoint x (y t) (hy t), by
    apply continuous_induced_rng.mpr
    have hh (t : unitInterval) :
        (verticalPoint x (y t) (hy t) : ℂ) = x + (y t : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [verticalPoint]
    simp only [Function.comp_def, hh]
    unfold y
    fun_prop⟩
  have h₀ : F 0 = w := by
    refine UpperHalfPlane.ext_re_im hw.symm ?_
    change y 0 = w.im
    simp [y, d]
  have h₁ : F 1 = z := by
    refine UpperHalfPlane.ext_re_im h.1.1.symm ?_
    change y 1 = z.im
    simp [y]
  have he : F 1 = (γ : SL(2, ℝ)) • F 0 := by rw [h₁, h₀]; exact hγ.symm
  have hn : γ ≠ 1 := by
    intro e
    rw [e, one_smul] at hγ
    exact hi.ne (congrArg UpperHalfPlane.im hγ.symm)
  refine ⟨F, γ, he, h₁, by rwa [h₀], hn, fun _ => rfl, ?_⟩
  have hmem (t : unitInterval) (ht : t ∈ Ico (0 : unitInterval) 1) :
      F t ∈ {u : ℍ | u.re = x ∧ z.im < u.im} := by
    have htt : (t : ℝ) < 1 := ht.2
    exact ⟨rfl, lt_add_of_pos_right _ (mul_pos (sub_pos.mpr htt) hd)⟩
  intro s hs t ht e
  have heq := upperRay_injective Γ h (hmem s hs) (hmem t ht) e
  have hey : z.im + (1 - (s : ℝ)) * d = z.im + (1 - (t : ℝ)) * d :=
    congrArg UpperHalfPlane.im heq
  exact Subtype.ext (sub_right_inj.mp (mul_right_cancel₀ hd.ne' (add_left_cancel hey)))

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- For every first return with hyperbolic monodromy, the actual
primitive period already supplies the correctly ordered straightening. -/
theorem firstVerticalReturn_simple_geodesic_or_parabolic
    {x : ℝ} {z : ℍ} (h : firstVerticalReturn Γ x z) :
    ∃ γ : Γ, γ ≠ 1 ∧ (γ⁻¹ • z).re = x ∧ z.im < (γ⁻¹ • z).im ∧
      (|Matrix.trace (γ : SL(2, ℝ)).val| = 2 ∨
        ∃ ht : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
          (∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ) ∧
          InjOn (OrbitSurface.projection Γ ∘ hyperbolicAxis γ ht)
            (Ico 0 (translationLength (γ : SL(2, ℝ))))) := by
  obtain ⟨F, γ, he, hz, hdist, hn, hx, hs⟩ := firstVerticalReturn_simpleLoop Γ h
  have hw : γ⁻¹ • z = F 0 := by
    change (γ : SL(2, ℝ))⁻¹ • z = _
    rw [← hz, he, inv_smul_smul]
  refine ⟨γ, hn, by rw [hw]; exact hx 0, by rw [hw]; exact hdist, ?_⟩
  rcases lt_or_eq_of_le (HyperbolicMargulis.abs_trace_ge_two_of_mem Γ γ γ.property) with ht | ht
  · let f := SubgroupLoops.projectedLoop Γ F γ he
    exact Or.inr ⟨ht, primitive_of_simple_hyperbolic_lift Γ f hs F (fun _ => rfl) γ he ht,
      simple_hyperbolicAxis_injOn Γ f hs F (fun _ => rfl) γ he ht⟩
  · exact Or.inl ht.symm

end WP.Geometry.HyperbolicGaps
