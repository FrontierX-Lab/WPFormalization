import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceAxial

/-! Uniform compact conjugators for positive labels approaching a cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    {A : X → PSL2} {B : Y → PSL2} {L : X → ℝ} {N : Y → ℝ}

theorem compact_frames (ha : Continuous A) (hl : Continuous L)
    (hg : ∀ x, Good (A x)) (hℓ : ∀ x, IsAxial (A x) → physicalLength (A x) = L x) :
    ∃ K : Set PSL2, IsCompact K ∧
      ∀ x, IsAxial (A x) → ∃ y ∈ K, A x = y * q (upper (L x) 1) * y⁻¹ := by
  have loc (x : X) : ∃ (U : Set X) (K : Set PSL2), IsOpen U ∧ x ∈ U ∧ IsCompact K ∧
      ∀ z ∈ U, IsAxial (A z) → ∃ y ∈ K, A z = y * q (upper (L z) 1) * y⁻¹ := by
    obtain ⟨C,hC,he⟩ := upper_frame ha.continuousAt hl.continuousAt (hg x) hℓ
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds (C x)
    have hn : ∀ᶠ z in 𝓝 x, C z ∈ K := hC.eventually hx
    let U := {z | IsAxial (A z) → ∃ y ∈ K, A z = y * q (upper (L z) 1) * y⁻¹}
    refine ⟨interior U,K,isOpen_interior,mem_interior_iff_mem_nhds.mpr ?_,hK,
      fun _ hz => interior_subset hz⟩
    exact (hn.and he).mono fun z hz h => ⟨C z,hz.1,hz.2 h (hℓ z h)⟩
  choose U K hU hx hK he using loc
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨⋃ x ∈ s, K x,s.finite_toSet.isCompact_biUnion (fun x _ => hK x),?_⟩
  intro x h
  obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨y,hy,he'⟩ := he z x hx' h
  exact ⟨y,mem_iUnion₂.mpr ⟨z,hz,hy⟩,he'⟩

theorem compact_conjugators (ha : Continuous A) (hb : Continuous B)
    (hl : Continuous L) (hn : Continuous N)
    (hx : ∀ x, Good (A x)) (hy : ∀ y, Good (B y))
    (hℓ : ∀ x, IsAxial (A x) → physicalLength (A x) = L x)
    (hν : ∀ y, IsAxial (B y) → physicalLength (B y) = N y) :
    ∃ K : Set PSL2, IsCompact K ∧
      ∀ x y, IsAxial (A x) → IsAxial (B y) → 0 < L x → L x = N y →
        ∀ c : PSL2, A x = c * B y * c⁻¹ → ∃ m : ℤ, (A x) ^ m * c ∈ K := by
  obtain ⟨C,hC,hA⟩ := compact_frames ha hl hx hℓ
  obtain ⟨E,hE,hB⟩ := compact_frames hb hn hy hν
  obtain ⟨M,hM⟩ := (isCompact_range hl).bddAbove
  let F (p : ℝ × ℝ) := q (upper p.1 p.2)
  have hF : Continuous F := QuotientGroup.continuous_mk.comp continuous_upper
  let J := F '' (Icc 0 M ×ˢ Icc 0 1)
  have hJ : IsCompact J := (isCompact_Icc.prod isCompact_Icc).image hF
  refine ⟨C * J * E⁻¹,(hC.mul hJ).mul hE.inv,?_⟩
  intro x y ha' hb' hp hxy c hc
  obtain ⟨u,hu,hu'⟩ := hA x ha'
  obtain ⟨v,hv,hv'⟩ := hB y hb'
  rw [← hxy] at hv'
  let w := u⁻¹ * c * v
  let T := q (upper (L x) 1)
  have hw : T = w * T * w⁻¹ := by
    calc
      _ = u⁻¹ * A x * u := by rw [hu']; unfold T; group
      _ = _ := by rw [hc,hv']; dsimp only [w,T]; group
  obtain ⟨m,t,b,ht,hd,he⟩ := upper_period hp w hw
  have ht' : t ∈ Icc 0 M := ⟨ht.1, ht.2.trans (hM (mem_range_self x))⟩
  have hm : (A x) ^ m = u * T ^ m * u⁻¹ := by
    change (A x) ^ m = MulAut.conj u (T ^ m)
    rw [map_zpow]
    exact congrArg (fun z : PSL2 => z ^ m) hu'
  refine ⟨m,?_⟩
  have hf : q (upper t b) ∈ J := mem_image_of_mem F (show (t,b) ∈ Icc 0 M ×ˢ Icc 0 1 from
    ⟨ht',hd⟩)
  rw [hm,show u * T ^ m * u⁻¹ * c = u * q (upper t b) * v⁻¹ from by
    rw [← he]; dsimp only [w,T]; group]
  exact mul_mem_mul (mul_mem_mul hu hf) (inv_mem_inv.mpr hv)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
