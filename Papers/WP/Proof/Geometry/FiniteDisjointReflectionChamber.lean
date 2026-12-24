import Papers.WP.Proof.Geometry.ActualReflectionEvenSLFree

/-! Actual hyperbolic reflection chambers cut out by finitely many disjoint closed
outer half-planes. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial FiniteCut WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicGaussBonnet

variable {ι : Type*}

def finiteReflectionChamber (P : ι → SL(2, ℝ)) : Set ℍ :=
  {z | ∀ i, 0 ≤ ((P i)⁻¹ • z).re}

theorem isClosed_finiteReflectionChamber (P : ι → SL(2, ℝ)) :
    IsClosed (finiteReflectionChamber P) := by
  have he : finiteReflectionChamber P = ⋂ i, {z : ℍ | 0 ≤ ((P i)⁻¹ • z).re} := by
    ext z
    simp [finiteReflectionChamber]
  rw [he]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (UpperHalfPlane.continuous_re.comp (continuous_const_smul _))

theorem geodesicallyConvex_finiteReflectionChamber (P : ι → SL(2, ℝ)) :
    GeodesicallyConvex (finiteReflectionChamber P) := by
  apply geodesicallyConvex_of_klein_convex
  let S := ⋂ i, {w : ℂ | 0 ≤ boundaryAxisAffine (P i) w}
  have hS : Convex ℝ S := convex_iInter fun i =>
    (convex_Ici (0 : ℝ)).affine_preimage (boundaryAxisAffine (P i)).toAffineMap
  have hK : range klein = Metric.ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact (kleinHomeomorph z).property
    · intro hw
      exact ⟨kleinHomeomorph.symm ⟨w, hw⟩,
        congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)⟩
  have hImage : klein '' finiteReflectionChamber P = range klein ∩ S := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_range_self z, mem_iInter.mpr fun i => ?_⟩
      exact le_of_not_gt fun hn => (hz i).not_gt ((boundaryAffine_neg_iff (P i) z).mp hn)
    · rintro ⟨⟨z, rfl⟩, hz⟩
      refine ⟨z, fun i => le_of_not_gt fun hn => ?_, rfl⟩
      exact (mem_iInter.mp hz i : 0 ≤ boundaryAxisAffine (P i) (klein z)).not_gt
        ((boundaryAffine_neg_iff (P i) z).mpr hn)
  rw [hImage, hK]
  exact (convex_ball _ _).inter hS

theorem mem_interior_finiteReflectionChamber [Finite ι] (P : ι → SL(2, ℝ))
    (z : ℍ) (hz : ∀ i, 0 < ((P i)⁻¹ • z).re) :
    z ∈ interior (finiteReflectionChamber P) := by
  let U := ⋂ i, {y : ℍ | 0 < ((P i)⁻¹ • y).re}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (UpperHalfPlane.continuous_re.comp (continuous_const_smul _))
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hU.mem_nhds (mem_iInter.mpr hz : z ∈ U))
  intro y hy i
  have h : 0 < ((P i)⁻¹ • y).re := mem_iInter.mp hy i
  exact h.le

theorem frontier_finiteReflectionChamber [Finite ι] (P : ι → SL(2, ℝ))
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0}) :
    frontier (finiteReflectionChamber P) = ⋃ i, range (conjugateAxis (P i)) := by
  rw [(isClosed_finiteReflectionChamber P).frontier_eq]
  ext z
  constructor
  · intro hz
    by_contra hn
    apply hz.2
    apply mem_interior_finiteReflectionChamber
    intro i
    have hne : ((P i)⁻¹ • z).re ≠ 0 := fun he =>
      hn (mem_iUnion.mpr ⟨i, (frame_axis_iff _ _).mpr he⟩)
    exact lt_of_le_of_ne (hz.1 i) hne.symm
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hzero := (frame_axis_iff _ _).mp hi
    refine ⟨fun j => ?_, ?_⟩
    · by_cases he : j = i
      · simp only [he, hzero, le_refl]
      · exact le_of_not_gt fun hj =>
          Set.disjoint_left.mp (hDisjoint he) hj.le hzero.le
    · have hiNeg := axis_subset_closure_negative (P i) hi
      have hCompl : {y : ℍ | ((P i)⁻¹ • y).re < 0} ⊆ (finiteReflectionChamber P)ᶜ :=
        fun _ hneg hn => (hn i).not_gt hneg
      have h' := closure_mono hCompl hiNeg
      rw [closure_compl] at h'
      exact h'

theorem locallyGeodesicBoundary_finiteReflectionChamber [Finite ι]
    (P : ι → SL(2, ℝ))
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0}) :
    LocallyGeodesicBoundary (finiteReflectionChamber P) := by
  classical
  intro z hz
  have hf := frontier_finiteReflectionChamber P hDisjoint
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hf ▸ hz)
  let U := ⋂ j : {j // j ≠ i}, {y : ℍ | 0 < ((P j)⁻¹ • y).re}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (UpperHalfPlane.continuous_re.comp (continuous_const_smul _))
  have hzU : z ∈ U := by
    apply mem_iInter.mpr
    intro j
    change 0 < ((P j)⁻¹ • z).re
    exact lt_of_not_ge fun hj => Set.disjoint_left.mp (hDisjoint j.property) hj
      ((frame_axis_iff _ _).mp hi).le
  refine ⟨P i, U, hU, hzU, ?_⟩
  rw [hf]
  ext y
  constructor
  · rintro ⟨hyU, hy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    have he : j = i := by
      by_contra hn
      have h : 0 < ((P j)⁻¹ • y).re := mem_iInter.mp hyU ⟨j, hn⟩
      exact h.ne' ((frame_axis_iff _ _).mp hj)
    exact ⟨hyU, he ▸ hj⟩
  · exact fun h => ⟨h.1, mem_iUnion.mpr ⟨i, h.2⟩⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
