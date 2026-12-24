import Papers.WP.Proof.Geometry.MarkedParabolicPants.RelativeMarkedTransportWeights
import Papers.WP.Proof.Geometry.MarkedParabolicPants.PositiveMatrixHyperbolicChart
import Mathlib.Algebra.BigOperators.Finprod

/-! Equivariant positive-matrix averaging glues the genuine local motions and
retains exactly the prescribed cusp motion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Topology Matrix
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

abbrev MarkedWeightIndex := Bool × FreeGroup Bool

section Fixed

variable {ρ : FreeGroup Bool →* SL(2,ℝ)} {K B H : Set ℍ}
variable (W : RelativeMarkedWeights ρ K B H)

def markedWeight (i : MarkedWeightIndex) (z : ℍ) : ℝ :=
  if i.1 then W.relative ((ρ i.2)⁻¹ • z : ℍ) else W.ordinary ((ρ i.2)⁻¹ • z : ℍ)

theorem markedWeight_nonneg (i : MarkedWeightIndex) (z : ℍ) : 0 ≤ markedWeight W i z := by
  unfold markedWeight
  split_ifs
  · exact W.relativeNonneg _
  · exact W.ordinaryNonneg _

theorem markedWeight_continuous (i : MarkedWeightIndex) : Continuous (markedWeight W i) := by
  unfold markedWeight
  split_ifs
  · exact W.relativeSmooth.continuous.comp (UpperHalfPlane.continuous_coe.comp (continuous_const_smul _))
  · exact W.ordinarySmooth.continuous.comp (UpperHalfPlane.continuous_coe.comp (continuous_const_smul _))

theorem markedWeight_locallyFinite
    (hF : ∀ C : Set ℍ, IsCompact C →
      ({g : FreeGroup Bool | ∃ z ∈ C, ρ g • z ∈ C} : Set (FreeGroup Bool)).Finite) :
    LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)) := by
  intro z
  let C := W.ordinaryCarrier ∪ W.relativeCarrier
  have hC := W.ordinaryCompact.union W.relativeCompact
  obtain ⟨V,hV,hFV⟩ := locallyFinite_marked_compact_translates ρ hF hC z
  refine ⟨V,hV,?_⟩
  have hT : ((univ : Set Bool) ×ˢ {g : FreeGroup Bool |
      (((fun p : ℍ => ρ g • p) '' C) ∩ V).Nonempty}).Finite :=
    (Set.finite_univ : (univ : Set Bool).Finite).prod hFV
  apply hT.subset
  rintro ⟨j,g⟩ ⟨z',hz',hzV⟩
  refine ⟨mem_univ _,z',⟨(ρ g)⁻¹ • z',?_,smul_inv_smul _ _⟩,hzV⟩
  change markedWeight W (j,g) z' ≠ 0 at hz'
  cases j
  · exact Or.inl (W.ordinarySupported _ hz')
  · exact Or.inr (W.relativeSupported _ hz')

/-- The domain where there is at least one genuine supported chart. -/
def markedAverageDomain : Set ℍ := {z | ∃ i, markedWeight W i z ≠ 0}

theorem markedAverageDomain_open : IsOpen (markedAverageDomain W) := by
  have he : markedAverageDomain W = ⋃ i, support (markedWeight W i) := by
    ext z
    simp [markedAverageDomain,mem_support]
  rw [he]
  exact isOpen_iUnion fun i => (markedWeight_continuous W i).isOpen_support

theorem markedAverageDomain_covers : K ∪ B ⊆ markedAverageDomain W := by
  intro z hz
  obtain ⟨g,hg⟩ := (mem_markedSaturation_iff ρ _ z).mp (W.covers hz)
  rcases hg with h | h
  · exact ⟨(false,g),h⟩
  · exact ⟨(true,g),h⟩

theorem markedWeight_translate (i : MarkedWeightIndex) (g : FreeGroup Bool) (z : ℍ) :
    markedWeight W (i.1,g*i.2) (ρ g • z) = markedWeight W i z := by
  have he : (ρ (g*i.2))⁻¹ • (ρ g • z) = (ρ i.2)⁻¹ • z := by
    rw [map_mul,_root_.mul_inv_rev,mul_smul,inv_smul_smul]
  unfold markedWeight
  rw [he]

theorem markedAverageDomain_invariant (g : FreeGroup Bool) {z : ℍ}
    (hz : z ∈ markedAverageDomain W) : ρ g • z ∈ markedAverageDomain W := by
  obtain ⟨i,hi⟩ := hz
  refine ⟨(i.1,g*i.2),?_⟩
  rwa [markedWeight_translate]

end Fixed

section Moving

variable {ρ : FreeGroup Bool →* SL(2,ℝ)} {K B H : Set ℍ}
variable (W : RelativeMarkedWeights ρ K B H)
variable (moving : ℝ → FreeGroup Bool →* SL(2,ℝ)) (motion : ℝ → ℍ → ℍ)

def markedAnchor (t : ℝ) (i : MarkedWeightIndex) (z : ℍ) : ℍ :=
  let w := (ρ i.2)⁻¹ • z
  moving t i.2 • (if i.1 then motion t w else w)

theorem markedAnchor_translate (t : ℝ) (i : MarkedWeightIndex) (g : FreeGroup Bool) (z : ℍ) :
    markedAnchor (ρ := ρ) moving motion t (i.1,g*i.2) (ρ g • z) =
      moving t g • markedAnchor (ρ := ρ) moving motion t i z := by
  have he : (ρ (g*i.2))⁻¹ • (ρ g • z) = (ρ i.2)⁻¹ • z := by
    rw [map_mul,_root_.mul_inv_rev,mul_smul,inv_smul_smul]
  unfold markedAnchor
  dsimp only
  rw [he,map_mul,mul_smul]

def markedShapeSum (s : ℝ) (z : ℍ) : RealMatrixTwo :=
  ∑ᶠ i, markedWeight W i z • hyperbolicShape (markedAnchor (ρ := ρ) moving motion s i z)

private theorem markedShapeTerm_finite
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i))) (s : ℝ) (z : ℍ) :
    (support fun i => markedWeight W i z • hyperbolicShape (markedAnchor (ρ := ρ) moving motion s i z)).Finite := by
  apply (hF.point_finite z).subset
  intro i hi
  change markedWeight W i z ≠ 0
  intro h
  apply hi
  change markedWeight W i z • hyperbolicShape (markedAnchor (ρ := ρ) moving motion s i z) = 0
  rw [h,zero_smul]

theorem markedShapeSum_posDef
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s : ℝ) {z : ℍ} (hz : z ∈ markedAverageDomain W) :
    (markedShapeSum W moving motion s z).PosDef := by
  classical
  let S := (hF.point_finite z).toFinset
  have hs (i : MarkedWeightIndex) : i ∈ S ↔ markedWeight W i z ≠ 0 := (hF.point_finite z).mem_toFinset
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,(hs i).mpr hi⟩
  unfold markedShapeSum
  rw [finsum_eq_sum_of_support_subset _ (by
    intro i hi
    exact (hs i).mpr (fun hw => hi (by
      dsimp only
      rw [hw,zero_smul])))]
  exact Matrix.posDef_sum hS fun i hi =>
    (hyperbolicShape_posDef _).smul (lt_of_le_of_ne (markedWeight_nonneg W i z) ((hs i).mp hi).symm)

private def matrixCongruenceAddHom (A : SL(2,ℝ)) : RealMatrixTwo →+ RealMatrixTwo where
  toFun B := A.val * B * A.val.transpose
  map_zero' := by simp
  map_add' P Q := by rw [mul_add,add_mul]

theorem markedShapeSum_translate
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s : ℝ) (z : ℍ) (g : FreeGroup Bool) :
    markedShapeSum W moving motion s (ρ g • z) =
      (moving s g).val * markedShapeSum W moving motion s z * (moving s g).val.transpose := by
  let e : MarkedWeightIndex ≃ MarkedWeightIndex :=
    (Equiv.refl Bool).prodCongr (Equiv.mulLeft g)
  let L := matrixCongruenceAddHom (moving s g)
  change (∑ᶠ i, markedWeight W i (ρ g • z) • hyperbolicShape (markedAnchor (ρ := ρ) moving motion s i (ρ g • z))) =
    L (∑ᶠ i, markedWeight W i z • hyperbolicShape (markedAnchor (ρ := ρ) moving motion s i z))
  rw [L.map_finsum (markedShapeTerm_finite W moving motion hF s z)]
  conv_lhs => rw [← finsum_comp_equiv e]
  congr 1
  funext i
  change markedWeight W (i.1,g*i.2) (ρ g • z) •
      hyperbolicShape (markedAnchor (ρ := ρ) moving motion s (i.1,g*i.2) (ρ g • z)) =
    L (markedWeight W i z • hyperbolicShape (markedAnchor (ρ := ρ) moving motion s i z))
  rw [markedWeight_translate,markedAnchor_translate (ρ := ρ),hyperbolicShape_smul]
  change _ = (moving s g).val * (markedWeight W i z • _) * (moving s g).val.transpose
  rw [Matrix.mul_smul,Matrix.smul_mul]

/-- Where the chart weights are positive this is a genuine point of the
actual half-plane, with equivalence properties proved separately. -/
def markedAveragePoint (moving : ℝ → FreeGroup Bool →* SL(2,ℝ)) (motion : ℝ → ℍ → ℍ)
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s : ℝ) (z : ℍ) : ℍ := by
  classical
  exact if hz : z ∈ markedAverageDomain W then
    pointOfPositiveMatrix (markedShapeSum W moving motion s z)
      (markedShapeSum_posDef W moving motion hF s hz)
  else UpperHalfPlane.I

theorem markedAveragePoint_equivariant
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s : ℝ) (g : FreeGroup Bool) {z : ℍ} (hz : z ∈ markedAverageDomain W) :
    markedAveragePoint W moving motion hF s (ρ g • z) =
      moving s g • markedAveragePoint W moving motion hF s z := by
  have hgz := markedAverageDomain_invariant W g hz
  unfold markedAveragePoint
  rw [dite_eq_left hz,dite_eq_left hgz]
  have he := markedShapeSum_translate W moving motion hF s z g
  let B' := markedShapeSum W moving motion s z
  have hC : ((moving s g).val * B' * (moving s g).val.transpose).PosDef :=
    he ▸ markedShapeSum_posDef W moving motion hF s hgz
  let f (M : {X : RealMatrixTwo // X.PosDef}) := pointOfPositiveMatrix M.val M.property
  have hMat : (⟨markedShapeSum W moving motion s (ρ g • z),
      markedShapeSum_posDef W moving motion hF s hgz⟩ : {X : RealMatrixTwo // X.PosDef}) =
      ⟨(moving s g).val * B' * (moving s g).val.transpose,hC⟩ := Subtype.ext he
  exact (congrArg f hMat).trans (pointOfPositiveMatrix_conjugate _ _ _ _)

/-- Any collection of positive chart weights all supporting the same true
point gives that precise point after averaging. -/
theorem markedAveragePoint_eq_if_anchors_eq
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s : ℝ) {z : ℍ} (hz : z ∈ markedAverageDomain W) (v : ℍ)
    (hv : ∀ i, markedWeight W i z ≠ 0 → markedAnchor (ρ := ρ) moving motion s i z = v) :
    markedAveragePoint W moving motion hF s z = v := by
  classical
  let S := (hF.point_finite z).toFinset
  have hs (i : MarkedWeightIndex) : i ∈ S ↔ markedWeight W i z ≠ 0 := (hF.point_finite z).mem_toFinset
  have hS : S.Nonempty := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,(hs i).mpr hi⟩
  let c := ∑ i ∈ S, markedWeight W i z
  have hc : 0 < c := Finset.sum_pos
    (fun i hi => lt_of_le_of_ne (markedWeight_nonneg W i z) ((hs i).mp hi).symm) hS
  have he : markedShapeSum W moving motion s z = c • hyperbolicShape v := by
    unfold markedShapeSum
    rw [finsum_eq_sum_of_support_subset _ (by
      intro i hi
      exact (hs i).mpr (fun hw => hi (by
        dsimp only
        rw [hw,zero_smul])))]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hv i ((hs i).mp hi)])]
    exact Finset.sum_smul.symm
  unfold markedAveragePoint
  rw [dite_eq_left hz]
  let f (M : {X : RealMatrixTwo // X.PosDef}) := pointOfPositiveMatrix M.val M.property
  have hMat : (⟨markedShapeSum W moving motion s z,markedShapeSum_posDef W moving motion hF s hz⟩ :
      {X : RealMatrixTwo // X.PosDef}) = ⟨c • hyperbolicShape v,(hyperbolicShape_posDef v).smul hc⟩ :=
    Subtype.ext he
  exact (congrArg f hMat).trans ((pointOfPositiveMatrix_smul c hc _ (hyperbolicShape_posDef v)).trans
    (pointOfPositiveMatrix_hyperbolicShape v))

theorem markedAveragePoint_base
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s₀ : ℝ) (hρ : moving s₀ = ρ) (hm : ∀ z, motion s₀ z = z)
    {z : ℍ} (hz : z ∈ markedAverageDomain W) :
    markedAveragePoint W moving motion hF s₀ z = z := by
  apply markedAveragePoint_eq_if_anchors_eq W moving motion hF s₀ hz
  intro i _
  unfold markedAnchor
  simp only [hρ,hm,ite_self,smul_inv_smul]

theorem markedAveragePoint_relative
    (hF : LocallyFinite (fun i : MarkedWeightIndex => support (markedWeight W i)))
    (s : ℝ) {z : ℍ} (hz : z ∈ B)
    (hAnch : ∀ (g : FreeGroup Bool) (p : ℍ), p ∈ H → ρ g • p ∈ H →
      moving s g • motion s p = motion s (ρ g • p))
    (hBH : B ⊆ H) :
    markedAveragePoint W moving motion hF s z = motion s z := by
  have hu := markedAverageDomain_covers W (Or.inr hz)
  apply markedAveragePoint_eq_if_anchors_eq W moving motion hF s hu
  rintro ⟨j,g⟩ hj
  let p : ℍ := (ρ g)⁻¹ • z
  have hpB : p ∈ markedSaturation ρ B := by
    exact mem_iUnion.mpr ⟨g⁻¹,z,hz,by rw [map_inv]⟩
  cases j
  · have hP : p ∈ W.ordinaryCarrier := W.ordinarySupported p hj
    exact False.elim ((Set.disjoint_left.mp W.ordinaryAvoids) hP hpB)
  · have hP : p ∈ H := W.relativeInside (W.relativeSupported p hj)
    have hZ : ρ g • p = z := smul_inv_smul _ _
    exact (hAnch g p hP (hZ.symm ▸ hBH hz)).trans (congrArg (motion s) hZ)

#print axioms markedAveragePoint_equivariant
#print axioms markedAveragePoint_relative

end Moving
end WP.V5.Stage1.MarkedPantsFamilyProposal
