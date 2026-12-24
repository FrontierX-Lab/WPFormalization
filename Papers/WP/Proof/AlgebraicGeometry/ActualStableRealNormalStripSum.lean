import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalRepresentatives

/-! Unfold a complete physical gap by the primitive translation lattice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

open scoped ENNReal

theorem sum_strips {x : ℝ} (hx : 0 < x) {V : Set ℝ} (hV : MeasurableSet V) :
    (∑' k : ℤ, volume (Ico 0 x ∩ (fun s => s + k * x) ⁻¹' V)) = volume V := by
  let f (k : ℤ) (s : ℝ) := s + k * x
  let E (k : ℤ) := V ∩ (fun s => s - k * x) ⁻¹' Ico 0 x
  have h (k : ℤ) : volume (Ico 0 x ∩ (f k) ⁻¹' V) = volume (E k) := by
    have he : Ico 0 x ∩ (f k) ⁻¹' V = (f k) ⁻¹' E k := by
      ext s
      simp only [mem_inter_iff, mem_preimage, f, E, add_sub_cancel_right, and_comm]
    rw [he]
    unfold f
    rw [measure_preimage_add_right]
  have hm (k : ℤ) : MeasurableSet (E k) :=
    hV.inter (measurableSet_Ico.preimage (by fun_prop))
  have hd : Pairwise (fun k m => Disjoint (E k) (E m)) := by
    intro k m hn
    apply Set.disjoint_left.mpr
    rintro s ⟨_, hk⟩ ⟨_, hm'⟩
    apply hn
    exact (existsUnique_sub_zsmul_mem_Ico hx s 0).unique
      (by rw [zero_add, zsmul_eq_mul]; exact hk)
      (by rw [zero_add, zsmul_eq_mul]; exact hm')
  have he : (⋃ k, E k) = V := by
    ext s
    rw [mem_iUnion]
    constructor
    · rintro ⟨_, h', _⟩
      exact h'
    intro h'
    obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hx s 0
    rw [zero_add, zsmul_eq_mul] at hk
    exact ⟨k, h', hk⟩
  exact (tsum_congr h).trans ((measure_iUnion hd hm).symm.trans (congrArg volume he))

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
  (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
  {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
theorem active_sum (h : ∀ᵐ s : ℝ, ∃! j, s ∈ gap hG o ho i j) :
    (∑' j : representatives hG o ho i x, volume (gap hG o ho i j.val)) = ENNReal.ofReal x := by
  let _ := countable_walls o ho hc hv hb
  let D : representatives hG o ho i x × ℤ → Set ℝ := strip hG o ho i
  have he : (⋃ p, D p) =ᵐ[volume] Ico 0 x := by
    filter_upwards [h] with s hs
    apply propext
    refine ⟨fun he => (mem_iUnion.mp he).choose_spec.1, fun hs' => ?_⟩
    exact mem_iUnion.mpr (strip_cover hG o ho i hc hv hb hx hs' hs.choose hs.choose_spec.1)
  have hm (p : representatives hG o ho i x × ℤ) : MeasurableSet (D p) :=
    measurableSet_Ico.inter ((gap_open hG o ho i hc hv hb hx p.1.val).measurableSet.preimage
      (by fun_prop))
  have hh := measure_iUnion (μ := volume) (f := D) (strip_disjoint hG o ho i hc hv hb hx) hm
  rw [measure_congr he, Real.volume_Ico, sub_zero, ENNReal.tsum_prod'] at hh
  refine Eq.trans ?_ hh.symm
  apply tsum_congr
  intro j
  exact (sum_strips hx.1 (gap_open hG o ho i hc hv hb hx j.val).measurableSet).symm

end WP.Geometry.HyperbolicGaps.Normal
