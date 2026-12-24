import Papers.WP.Proof.Geometry.FiniteParabolicCusps

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel

/-- Equality of the actual regions is exactly the original group's
conjugacy relation, allowing inversion and no other identification. -/
theorem cuspRegion_eq_iff_conjugate_or_inverse (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4)
    (γ δ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (hδ : δ ∈ primitiveParabolics Γ) :
    cuspRegion Γ e γ = cuspRegion Γ e δ ↔
      ∃ b : Γ, δ = b * γ * b⁻¹ ∨ δ = b * γ⁻¹ * b⁻¹ := by
  constructor
  · intro hh
    obtain ⟨p,hp⟩ := cuspRegion_nonempty Γ e he hesmall γ hγ
    exact primitive_conjugate_of_cuspRegion_inter Γ e hesmall γ δ hγ hδ p hp (hh ▸ hp)
  · exact cuspRegion_eq_of_conjugate_or_inverse Γ e γ δ

/-- A setoid on the existing primitive parabolic elements, using their actual
standard region. Its exact conjugacy/inversion meaning is proved below. -/
def parabolicCuspSetoid (Γ : Subgroup SL(2, ℝ)) : Setoid (primitiveParabolics Γ) where
  r a b := cuspRegion Γ (1 / 4) a.val = cuspRegion Γ (1 / 4) b.val
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h k => h.trans k⟩

def ParabolicCuspClass (Γ : Subgroup SL(2, ℝ)) := Quotient (parabolicCuspSetoid Γ)

/-- The class-to-region map is built from the original quotient class,
not assumed injective or complete. -/
def cuspClassRegion (Γ : Subgroup SL(2, ℝ)) : ParabolicCuspClass Γ → cuspRegions Γ (1 / 4) :=
  Quotient.lift (fun γ : primitiveParabolics Γ =>
    ⟨cuspRegion Γ (1 / 4) γ.val,⟨γ.val,γ.property,rfl⟩⟩)
      (fun _ _ h => Subtype.ext h)

theorem cuspClassRegion_injective (Γ : Subgroup SL(2, ℝ)) :
    Function.Injective (cuspClassRegion Γ) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro γ δ h
  apply Quotient.sound
  exact congrArg Subtype.val h

theorem cuspClassRegion_surjective (Γ : Subgroup SL(2, ℝ)) :
    Function.Surjective (cuspClassRegion Γ) := by
  rintro ⟨s,γ,hγ,rfl⟩
  exact ⟨Quotient.mk _ ⟨γ,hγ⟩,rfl⟩

def cuspClassEquivRegions (Γ : Subgroup SL(2, ℝ)) :
    ParabolicCuspClass Γ ≃ cuspRegions Γ (1 / 4) :=
  Equiv.ofBijective (cuspClassRegion Γ)
    ⟨cuspClassRegion_injective Γ,cuspClassRegion_surjective Γ⟩

/-- The quotient is exactly the actual unoriented primitive parabolic
conjugacy quotient of Γ, rather than a chosen finite label set. -/
theorem parabolicCuspClass_eq_iff (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ δ : primitiveParabolics Γ) :
    (Quotient.mk (parabolicCuspSetoid Γ) γ : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) δ ↔
      ∃ b : Γ, δ.val = b * γ.val * b⁻¹ ∨ δ.val = b * γ.val⁻¹ * b⁻¹ := by
  rw [Quotient.eq]
  exact cuspRegion_eq_iff_conjugate_or_inverse Γ (1 / 4) (by norm_num) (by norm_num)
    γ.val δ.val γ.property δ.property

/-- Finite area implies finitely many actual unoriented primitive parabolic
conjugacy classes. No topological-end or genus classification is asserted here. -/
theorem finite_parabolicCuspClass (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    Finite (ParabolicCuspClass Γ) := by
  let : Finite (cuspRegions Γ (1 / 4)) :=
    (cuspRegions_finite Γ hf (1 / 4) (by norm_num) (by norm_num)).to_subtype
  exact Finite.of_injective (cuspClassRegion Γ) (cuspClassRegion_injective Γ)

end WP.Geometry.HyperbolicCusps
