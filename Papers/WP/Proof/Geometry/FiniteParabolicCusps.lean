import Papers.WP.Proof.Geometry.DisjointParabolicCusps
import Papers.WP.Proof.Geometry.FiniteAreaFamilies

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Topology MeasureTheory

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel

/-- A genuine primitive cusp region has positive area and is nonempty. -/
theorem cuspRegion_nonempty (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) : (cuspRegion Γ e γ).Nonempty := by
  have hp := projected_parabolic_horoball_area_pos Γ γ hγ.1 hγ.2.1 hγ.2.2 e he hesmall
  change 0 < OrbitSurface.area Γ (cuspRegion Γ e γ) at hp
  by_contra hh
  rw [Set.not_nonempty_iff_eq_empty.mp hh,measure_empty] at hp
  exact lt_irrefl _ hp

/-- Finite original ambient area forces finitely many distinct actual
parabolic cusp regions. No prior cusp class list or finite-type premise is used. -/
theorem cuspRegions_finite (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) : (cuspRegions Γ e).Finite := by
  apply WP.Geometry.MeasurePacking.finite_family_of_measure_lower_bound
    (OrbitSurface.area Γ) hf (cuspRegions Γ e) id
    (fun _ hs => ?_) (cuspRegions_pairwiseDisjoint Γ e hesmall)
    (2 * Real.sinh e) (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  · rintro _ ⟨γ,hγ,rfl⟩
    exact (area_projected_parabolic_horoball Γ γ hγ.1 hγ.2.1 hγ.2.2 e he hesmall).ge
  · obtain ⟨γ,_,rfl⟩ := hs
    exact (isOpen_cuspRegion Γ e γ).measurableSet

/-- A finite set built from the actual region family after proving finiteness. -/
def finiteCuspRegions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) : Finset (Set (OrbitSurface Γ)) :=
  (cuspRegions_finite Γ hf e he hesmall).toFinset

@[simp] theorem mem_finiteCuspRegions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) (s : Set (OrbitSurface Γ)) :
    s ∈ finiteCuspRegions Γ hf e he hesmall ↔ s ∈ cuspRegions Γ e :=
  Set.Finite.mem_toFinset _

/-- The number of actual disjoint cusp regions is bounded by their exact
common area and the original finite area of the same surface. -/
theorem finiteCuspRegions_card_area_bound (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    ((finiteCuspRegions Γ hf e he hesmall).card : ℝ) * (2 * Real.sinh e) ≤
      (OrbitSurface.area Γ univ).toReal := by
  apply WP.Geometry.MeasurePacking.finset_card_mul_le_measure
    (OrbitSurface.area Γ) hf (finiteCuspRegions Γ hf e he hesmall) id
  · intro s hs
    obtain ⟨γ,_,rfl⟩ := (mem_finiteCuspRegions Γ hf e he hesmall s).mp hs
    exact (isOpen_cuspRegion Γ e γ).measurableSet
  · intro s hs t ht hne
    exact cuspRegions_pairwiseDisjoint Γ e hesmall
      ((mem_finiteCuspRegions Γ hf e he hesmall s).mp hs)
      ((mem_finiteCuspRegions Γ hf e he hesmall t).mp ht) hne
  · exact (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he)).le
  · intro s hs
    obtain ⟨γ,hγ,rfl⟩ := (mem_finiteCuspRegions Γ hf e he hesmall s).mp hs
    exact (area_projected_parabolic_horoball Γ γ hγ.1 hγ.2.1 hγ.2.2 e he hesmall).ge

end WP.Geometry.HyperbolicCusps
