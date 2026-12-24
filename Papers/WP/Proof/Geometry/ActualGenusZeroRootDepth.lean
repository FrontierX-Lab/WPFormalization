import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement

/-! The exact finite genus-zero root-depth normalization (Y.12). -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicCusps

open Set MeasureTheory Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [Fintype (ParabolicCuspClass Γ)]

/-- On the actual genus-zero type with n+1 cusps and original total
area 2π(n−1), the normalized area-root tail of the actual distance to
the retained core is exactly (Y.12). -/
theorem actual_genus_zero_root_depth_tail (n : ℕ) (hn : 1<n)
    (hCusps : Fintype.card (ParabolicCuspClass Γ)=n+1)
    (hArea : OrbitSurface.area Γ univ = ENNReal.ofReal (2*Real.pi*((n:ℝ)-1))) :
    ∃ P : ParabolicCuspClass Γ → SL(2,ℝ), ∃ T : OrbitSurface Γ → OrbitSurface Γ,
      Measurable T ∧ range T =
        (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ ∧
      ∀ u : ℝ, 0<u →
        ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ)
          {x | u < infDist x (range T)} =
          ENNReal.ofReal (((n:ℝ)+1)*Real.exp (-u)/(2*Real.pi*((n:ℝ)-1))) := by
  obtain ⟨P,T,hT,_,_,hRange,hD,_,hTail⟩ := actual_complete_unit_cusp_displacement_tail Γ
  refine ⟨P,T,hT,hRange,?_⟩
  intro u hu
  simp_rw [hD]
  rw [hTail u hu.le,hCusps,hArea,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hN : 1<(n:ℝ) := by exact_mod_cast hn
  rw [ENNReal.ofReal_div_of_pos (show 0 < 2*Real.pi*((n:ℝ)-1) by positivity),Nat.cast_add,Nat.cast_one]

end WP.Geometry.HyperbolicCusps
