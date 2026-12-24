import Papers.WP.Proof.Geometry.ActualFinitePrimitiveCuts

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

/-- A frame of the actual given primitive, chosen from its proved signed-frame theorem. -/
def actualPrimitiveFrame (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) : SL(2, ℝ) :=
  Classical.choose (exists_nonzero_parabolic_frame Γ γ hγ)

def actualPrimitivePeriod (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_nonzero_parabolic_frame Γ γ hγ))

theorem actualPrimitiveFrame_spec (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    actualPrimitivePeriod Γ γ hγ ≠ 0 ∧
      (inFrame (actualPrimitiveFrame Γ γ hγ) γ = unipotent (actualPrimitivePeriod Γ γ hγ) ∨
        inFrame (actualPrimitiveFrame Γ γ hγ) γ = -unipotent (actualPrimitivePeriod Γ γ hγ)) :=
  Classical.choose_spec (Classical.choose_spec (exists_nonzero_parabolic_frame Γ γ hγ))

/-- The true norm-one boundary pole of the original primitive isometry. -/
def actualPrimitivePole (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) : ℂ :=
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualPrimitiveFrame Γ γ hγ)) Complex.I

theorem actualPrimitivePole_norm (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    ‖actualPrimitivePole Γ γ hγ‖ = 1 :=
  norm_kleinAction_of_norm_one _ _
    (kleinActionDenom_pos_closed _ _ (by simp)).ne' (by simp)

theorem actualPrimitivePole_fixed (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
      (actualPrimitivePole Γ γ hγ) = actualPrimitivePole Γ γ hγ := by
  exact (cusp_boundary_stabilizer_iff Γ γ hγ (actualPrimitiveFrame Γ γ hγ)
    (actualPrimitivePeriod Γ γ hγ) (actualPrimitiveFrame_spec Γ γ hγ).1
    (actualPrimitiveFrame_spec Γ γ hγ).2 γ).mpr ⟨1, by simp⟩

/-- A primitive fixing the same true cusp pole equals the original primitive or its
inverse. This removes repetitions of actual horoballs, not just conjugacy classes. -/
theorem primitive_eq_or_inv_of_fixed_cusp_pole (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (β : Γ) (hβ : β ∈ primitiveParabolics Γ)
    (hfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (β : SL(2, ℝ)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) : β = γ ∨ β = γ⁻¹ := by
  obtain ⟨n, hn⟩ := cusp_boundary_fix_is_power Γ γ hγ P q hq hform β hfix
  have hc : Commute γ β := by rw [hn]; exact (Commute.refl γ).zpow_right n
  exact primitive_parabolic_eq_or_inv_of_commute Γ γ β hγ.1 hγ.2.1 hγ.2.2 hβ.1 hβ.2.2 hc

/-- A retained true primitive pole is an ORIGINAL ideal vertex of this same full PF. -/
theorem actualPrimitivePole_mem_full_iff_vertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) :
    actualPrimitivePole Γ γ hγ ∈ fullKleinPolyhedron Γ o F ↔
      ∃ i : ActualIdealIndex Γ o F hD,
        orderedDirichletVertex Γ o F hD i = actualPrimitivePole Γ γ hγ := by
  constructor
  · intro hp
    have hv := unit_circle_point_mem_dirichletVertices Γ hf o F hD _ hp
      (actualPrimitivePole_norm Γ γ hγ)
    change actualPrimitivePole Γ γ hγ ∈ (dirichletVertices Γ o F : Set ℂ) at hv
    rw [← orderedDirichletVertex_range Γ o F hD] at hv
    obtain ⟨i, hi⟩ := hv
    refine ⟨⟨i, ?_⟩, hi⟩
    rw [hi]
    exact actualPrimitivePole_norm Γ γ hγ
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact (orderedDirichletVertex_mem_extremePoints Γ o F hD i).1

/-- A genuine frame whose pole is outside the closed full PF has sufficiently deep
closed caps disjoint from that ENTIRE original PF. -/
theorem exists_height_cap_disjoint_full (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ)
    (P : SL(2, ℝ))
    (hpole : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ∉
      fullKleinPolyhedron Γ o F) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ H : ℝ, Y < H →
      Disjoint (actualClosedCuspCap P H) (fullKleinPolyhedron Γ o F) := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_fullKleinPolyhedron Γ o F).isOpen_compl.mem_nhds hpole)
  obtain ⟨Y, hY, hcap⟩ := exists_height_closed_cap_subset P ε hε
  exact ⟨Y, hY, fun H hH => disjoint_left.mpr fun x hx hxF => hs (hcap H hH hx) hxF⟩

/-- All retained primitive poles reduce to the produced original ideal-corner
primitives. No ideal ν-cycle or cycle-word hypothesis occurs. -/
theorem primitive_with_pole_in_full_eq_corner_or_inv (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
    (q : ActualIdealIndex Γ o F hD → ℝ)
    (hprim : ∀ i, γ i ∈ primitiveParabolics Γ) (hq : ∀ i, q i ≠ 0)
    (hform : ∀ i, inFrame (P i) (γ i) = unipotent (q i) ∨
      inFrame (P i) (γ i) = -unipotent (q i))
    (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (β : Γ) (hβ : β ∈ primitiveParabolics Γ)
    (hβpole : actualPrimitivePole Γ β hβ ∈ fullKleinPolyhedron Γ o F) :
    ∃ i : ActualIdealIndex Γ o F hD, β = γ i ∨ β = (γ i)⁻¹ := by
  obtain ⟨i, hi⟩ := (actualPrimitivePole_mem_full_iff_vertex Γ hf o F hD β hβ).mp hβpole
  refine ⟨i, primitive_eq_or_inv_of_fixed_cusp_pole Γ (γ i) (hprim i) (P i) (q i)
    (hq i) (hform i) β hβ ?_⟩
  rw [← hpole i, hi]
  exact actualPrimitivePole_fixed Γ β hβ

end WP.Geometry.HyperbolicDirichlet
