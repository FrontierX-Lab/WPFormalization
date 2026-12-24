import Papers.WP.Proof.Geometry.CompactConvexIncidentAngleTotals

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric InnerProductGeometry

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CenterFans
open WP.Geometry.ConeAnglePartitions Axial

/-- A nonempty-interior convex set with this actual straight frontier has the full
closed halfplane germ, not merely an inclusion in the supporting halfplane. -/
lemma convex_straight_frontier_halfplane_germ (S : Set ℂ) (hS : Convex ℝ S)
    (c z : ℂ) (hc : c ∈ interior S) (hz : z ∈ S) (f : ℂ →ᴬ[ℝ] ℝ)
    (hfc : f c < 0) (hfz : f z = 0) (hsub : ∀ x ∈ S, f x ≤ 0)
    (r : ℝ) (hr : 0 < r)
    (hfront : ∀ x ∈ ball z r, x ∈ frontier S ↔ f x = 0)
    (hclosed : ∀ x ∈ ball z r, x ∈ frontier S → x ∈ S) :
    ∀ x ∈ ball z r, x ∈ S ↔ f x ≤ 0 := by
  let A : Set ℂ := ball z r ∩ {x | f x < 0}
  have hA : IsOpen A := isOpen_ball.inter (isOpen_lt f.continuous continuous_const)
  have hAc : Convex ℝ A := (convex_ball z r).inter
    ((convex_Iio (0 : ℝ)).affine_preimage f.toAffineMap)
  have hdis : Disjoint (frontier (interior S)) A := by
    apply Set.disjoint_left.mpr
    intro x hx hxA
    have he := (hfront x hxA.1).mp (frontier_interior_subset hx)
    exact (ne_of_lt hxA.2) he
  have hcl : IsClopen ((Subtype.val : A → ℂ) ⁻¹' interior S) :=
    isClopen_preimage_val isOpen_interior hdis
  let v := c - z
  let t := min (1 / 2 : ℝ) (r / (2 * (‖v‖ + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htr : t * (‖v‖ + 1) ≤ r / 2 := by
    have hh := (min_le_right (1 / 2 : ℝ) (r / (2 * (‖v‖ + 1))))
    have hden : 0 < 2 * (‖v‖ + 1) := by positivity
    have hm := (le_div_iff₀ hden).mp hh
    nlinarith
  let y := z + t • v
  have hyS : y ∈ interior S := hS.add_smul_sub_mem_interior hz hc ⟨ht, ht1⟩
  have hyB : y ∈ ball z r := by
    rw [mem_ball, dist_eq_norm]
    change ‖z + t • v - z‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have hyf : f y < 0 := by
    have he : f.contLinear (c - z) = f c - f z := f.contLinear_map_vsub c z
    have hy : f y = f z + t * (f c - f z) := by
      calc
        f y = f z + t * f.contLinear (c - z) := by
          simpa only [y, v, ContinuousAffineMap.map_vadd, vadd_eq_add, smul_eq_mul,
            ContinuousLinearMap.map_smul, add_comm] using f.map_vadd z (t • v)
        _ = _ := by rw [he]
    rw [hy, hfz]
    nlinarith
  have hne : ((Subtype.val : A → ℂ) ⁻¹' interior S).Nonempty :=
    ⟨⟨y, hyB, hyf⟩, hyS⟩
  let : PreconnectedSpace A := Subtype.preconnectedSpace hAc.isPreconnected
  have hall := hcl.eq_univ hne
  intro x hx
  constructor
  · exact hsub x
  · intro hfx
    rcases hfx.lt_or_eq with hlt | heq
    · have hm : (⟨x, hx, hlt⟩ : A) ∈ (Subtype.val ⁻¹' interior S) := by
        rw [hall]
        trivial
      exact interior_subset hm
    · exact hclosed x hx ((hfront x hx).mpr heq)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma boundaryAffine_no_zero_domain_interior (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∀ x ∈ interior (klein '' C), boundaryAxisAffine P x ≠ 0 := by
  intro x hx hzero
  obtain ⟨z, _, rfl⟩ := interior_subset hx
  have hzI : z ∈ interior C := by
    rw [← preimage_interior_klein_image]
    exact hx
  exact disjoint_interior_frontier.le_bot
    ⟨hzI, hP ((boundaryAxisAffine_zero_iff P z).mp hzero)⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma boundaryAffine_domain_support (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    centerOrientedAffine (boundaryAxisAffine P) (klein o) (klein o) < 0 ∧
      ∀ x ∈ klein '' C, centerOrientedAffine (boundaryAxisAffine P) (klein o) x ≤ 0 := by
  have hoS : klein o ∈ interior (klein '' C) := by
    change o ∈ klein ⁻¹' interior (klein '' C)
    rwa [preimage_interior_klein_image]
  have hne := boundaryAffine_no_zero_domain_interior C P hP _ hoS
  have hneg := centerOrientedAffine_neg (boundaryAxisAffine P) (klein o) hne
  refine ⟨hneg, affine_nonpos_of_no_interior_zero _ (convex_klein_image C hconv) _ hoS _ hneg ?_⟩
  intro x hx he
  exact boundaryAffine_no_zero_domain_interior C P hP x hx
    ((centerOrientedAffine_zero _ _ _).mp he)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Ordinary local geodesic boundary and convexity construct a genuine closed halfdisk
in the actual Klein chart, with the full original normalized boundary line retained. -/
theorem exists_actual_boundary_halfplane_germ (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : ℍ) (hz : z ∈ frontier C) :
    ∃ (P : SL(2, ℝ)) (r : ℝ), 0 < r ∧
      z ∈ range (conjugateAxis P) ∧ range (conjugateAxis P) ⊆ frontier C ∧
      let f := centerOrientedAffine (boundaryAxisAffine P) (klein o)
      f (klein o) < 0 ∧ f (klein z) = 0 ∧
      (∀ x ∈ klein '' C, f x ≤ 0) ∧
      ∀ x ∈ ball (klein z) r, x ∈ klein '' C ↔ f x ≤ 0 := by
  obtain ⟨P, hzP, hP⟩ := normalized_complete_boundary C hgeo z hz
  obtain ⟨s, hs⟩ := hzP
  obtain ⟨U, hU, hzU, hEq⟩ := boundaryLine_local C hgeo P hP s
  rw [hs] at hzU
  have hK : IsOpenMap klein := klein_chart_openEmbedding.isOpenMap
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hK U hU).mem_nhds ⟨z, hzU, rfl⟩)
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  have hfc := (boundaryAffine_domain_support C o hconv ho P hP).1
  have hsub := (boundaryAffine_domain_support C o hconv ho P hP).2
  have hfz : f (klein z) = 0 := (centerOrientedAffine_zero _ _ _).mpr
    ((boundaryAxisAffine_zero_iff P z).mpr ⟨s, hs⟩)
  refine ⟨P, r, hr, ⟨s, hs⟩, hP, hfc, hfz, hsub, ?_⟩
  apply convex_straight_frontier_halfplane_germ (klein '' C) (convex_klein_image C hconv)
    (klein o) (klein z)
    (by change o ∈ klein ⁻¹' interior (klein '' C); rwa [preimage_interior_klein_image])
    ⟨z, hc.frontier_subset hz, rfl⟩ f hfc hfz hsub r hr
  · intro x hx
    obtain ⟨w, hwU, rfl⟩ := hball hx
    have hw : klein w ∈ frontier (klein '' C) ↔ w ∈ frontier C := by
      change w ∈ klein ⁻¹' frontier (klein '' C) ↔ _
      rw [preimage_frontier_klein_image]
    rw [hw, centerOrientedAffine_zero, boundaryAxisAffine_zero_iff]
    exact ⟨fun h => (hEq.subset ⟨hwU, h⟩).2,
      fun h => (hEq.symm.subset ⟨hwU, h⟩).2⟩
  · intro x hx hxf
    obtain ⟨w, hwU, rfl⟩ := hball hx
    have hw : w ∈ frontier C := by
      change w ∈ klein ⁻¹' frontier (klein '' C) at hxf
      rwa [preimage_frontier_klein_image] at hxf
    exact ⟨w, hc.frontier_subset hw, rfl⟩

/-- Nonzero real linear halfspaces have strict sign at every interior point. -/
lemma interior_linear_halfspace_strict (L : ℂ →L[ℝ] ℝ) (hL : L ≠ 0)
    (v : ℂ) (hv : v ∈ interior {x | L x ≤ 0}) : L v < 0 := by
  have hle : L v ≤ 0 := by
    exact (show v ∈ {x : ℂ | L x ≤ 0} from interior_subset hv)
  apply hle.lt_of_ne
  intro he
  have hveq : L v = 0 := he
  obtain ⟨u, hu⟩ : ∃ u : ℂ, L u ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, 0 < L w := by
    rcases hu.lt_or_gt with hn | hp
    · exact ⟨-u, by rw [map_neg]; linarith⟩
    · exact ⟨u, hp⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction v w r hr
  have hh : L (v + t • w) ≤ 0 := hb hx
  rw [map_add, map_smul, hveq, zero_add, smul_eq_mul] at hh
  exact (mul_pos ht hw).not_ge hh

lemma neg_mem_positiveCone_iff (a b v : ℂ) :
    v ∈ positiveCone (-a) (-b) ↔ -v ∈ positiveCone a b := by
  have h := mem_positiveCone_linear_iff
    (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
    (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ).injective a b (-v)
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.neg_apply, neg_neg] using h

/-- Genuine finite coverage of one closed halfplane gives the half-turn angle total.
The full-turn theorem is applied to the actual cones and their opposite cones. -/
theorem finite_halfplane_cone_angles_sum_pi {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (L : ℂ →L[ℝ] ℝ) (hL : L ≠ 0)
    (hab : ∀ i, 0 < cross (a i) (b i))
    (hcover : (⋃ i, positiveCone (a i) (b i)) = {v | L v ≤ 0})
    (hdisj : Pairwise (fun i j => Disjoint (interior (positiveCone (a i) (b i)))
      (interior (positiveCone (a j) (b j))))) :
    ∑ i, angle (a i) (b i) = Real.pi := by
  let aa : Bool × ι → ℂ := fun j => if j.1 then -a j.2 else a j.2
  let bb : Bool × ι → ℂ := fun j => if j.1 then -b j.2 else b j.2
  have hcross (j : Bool × ι) : 0 < cross (aa j) (bb j) := by
    obtain ⟨e, i⟩ := j
    cases e
    · exact hab i
    · simpa only [aa, bb, Bool.true_eq, ite_true, cross, Complex.neg_re, Complex.neg_im,
        neg_mul_neg] using hab i
  have hfull : (⋃ j, positiveCone (aa j) (bb j)) = univ := by
    ext v
    constructor
    · intro _
      trivial
    · intro _
      by_cases hv : L v ≤ 0
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset (show v ∈ {x | L x ≤ 0} from hv))
        exact mem_iUnion.mpr ⟨⟨false, i⟩, hi⟩
      · have hn : L (-v) ≤ 0 := by rw [map_neg]; linarith
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset (show -v ∈ {x | L x ≤ 0} from hn))
        exact mem_iUnion.mpr ⟨⟨true, i⟩, (neg_mem_positiveCone_iff _ _ _).mpr hi⟩
  have hsub (i : ι) : positiveCone (a i) (b i) ⊆ {v | L v ≤ 0} := by
    intro v hv
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i, hv⟩
  have hnsub (i : ι) : positiveCone (-a i) (-b i) ⊆ {v | (-L) v ≤ 0} := by
    intro v hv
    have hh := hsub i ((neg_mem_positiveCone_iff _ _ _).mp hv)
    change L (-v) ≤ 0 at hh
    change -(L v) ≤ 0
    simpa only [map_neg] using hh
  have hneg := linearEquiv_cones_interiors_disjoint
    (ContinuousLinearEquiv.neg ℝ : ℂ ≃L[ℝ] ℂ) a b hdisj
  have hpair : Pairwise (fun i j : Bool × ι =>
      Disjoint (interior (positiveCone (aa i) (bb i)))
        (interior (positiveCone (aa j) (bb j)))) := by
    rintro ⟨e, i⟩ ⟨d, j⟩ hne
    cases e <;> cases d
    · exact hdisj (fun he => hne (Prod.ext rfl he))
    · apply Set.disjoint_left.mpr
      intro v hi hj
      have hlt := interior_linear_halfspace_strict L hL v (interior_mono (hsub i) hi)
      have hgt := interior_linear_halfspace_strict (-L) (neg_ne_zero.mpr hL) v
        (interior_mono (hnsub j) hj)
      change -L v < 0 at hgt
      linarith
    · apply Set.disjoint_left.mpr
      intro v hi hj
      have hlt := interior_linear_halfspace_strict L hL v (interior_mono (hsub j) hj)
      have hgt := interior_linear_halfspace_strict (-L) (neg_ne_zero.mpr hL) v
        (interior_mono (hnsub i) hi)
      change -L v < 0 at hgt
      linarith
    · exact hneg (fun he => hne (Prod.ext rfl he))
  have hsum := finite_cone_angles_sum_two_pi aa bb hcross hfull hpair
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, aa, bb, Bool.false_eq_true,
    ite_false, ite_true, angle_neg_neg] at hsum
  linarith

section ActualAngles
variable (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

/-- Ordinary genuine local geodesic boundary gives the actual half-turn angle total;
the cone coverage, halfplane equality and angular partition are all proved here. -/
theorem sum_restricted_incident_angles_of_boundary
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (z : fundamentalDomain Γ C o) (hz : klein z ∈ (affineRegion f).extremePoints ℝ)
    (hzb : z.val ∈ frontier C) :
    ∑ γ : incidentTiles Γ o z.val,
      angle (closedKleinTangentMap z
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1)
        (closedKleinTangentMap z
          (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) =
      Real.pi := by
  obtain ⟨P, r, hr, _, _, hfc, hfz, _, hgerm⟩ :=
    exists_actual_boundary_halfplane_germ C o hc hconv ho hgeo z.val hzb
  let F := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  let rays := restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz
  obtain ⟨ε, hε, _, hcones, hcover⟩ :=
    exists_restricted_incident_common_chart_radius Γ C o hInv hc f hcompact hmodel hcenter z hz
  have hFz : F (klein z) = 0 := hfz
  have hval (t : ℝ) (v : ℂ) : F (klein z + t • v) = t * F.contLinear v := by
    have hh := F.map_vadd (klein z) (t • v)
    simpa only [vadd_eq_add, map_smul, smul_eq_mul, hFz, zero_add, add_comm] using hh
  have hhalf : (⋃ γ, positiveCone (rays γ).1 (rays γ).2) = {v | F.contLinear v ≤ 0} := by
    ext v
    obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v
      (min r ε) (lt_min hr hε)
    have hxr : klein z + t • v ∈ ball (klein z) r :=
      ball_subset_ball (min_le_left r ε) hx
    have hxε : klein z + t • v ∈ ball (klein z) ε :=
      ball_subset_ball (min_le_right r ε) hx
    constructor
    · intro hv
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp hv
      have hm : klein z + t • v ∈ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
        apply (hcones γ _ hxε).mpr
        rw [add_sub_cancel_left]
        exact (positive_smul_mem_cone_iff _ _ v t ht).mpr hγ
      have hC : klein z + t • v ∈ klein '' C := by
        obtain ⟨w, hw, he⟩ := hm
        exact ⟨w, (restrictedTile_eq Γ C o hInv γ ▸ hw).1, he⟩
      have hs := (hgerm _ hxr).mp hC
      rw [hval] at hs
      exact nonpos_of_mul_nonpos_right hs ht
    · intro hv
      have hs : F (klein z + t • v) ≤ 0 := by
        rw [hval]
        exact mul_nonpos_of_nonneg_of_nonpos ht.le hv
      have hC := (hgerm _ hxr).mpr hs
      have hm : klein z + t • v ∈ ⋃ γ : incidentTiles Γ o z.val,
          ball (klein z) ε ∩ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
        rw [← hcover]
        exact ⟨hC, hxε⟩
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp hm
      have hs := (hcones γ _ hxε).mp hγ.2
      rw [add_sub_cancel_left] at hs
      exact mem_iUnion.mpr ⟨γ, (positive_smul_mem_cone_iff _ _ v t ht).mp hs⟩
  let e := closedKleinTangentEquiv z.val
  let L := F.contLinear.comp e.symm.toContinuousLinearMap
  have hL : L ≠ 0 := by
    intro he
    have hh := congrArg (fun M : ℂ →L[ℝ] ℝ => M (e (klein o - klein z))) he
    change F.contLinear (e.symm (e (klein o - klein z))) = 0 at hh
    rw [e.symm_apply_apply] at hh
    have hv : F.contLinear (klein o - klein z) = F (klein o) - F (klein z) :=
      F.contLinear_map_vsub _ _
    rw [hfz, sub_zero] at hv
    exact (ne_of_lt hfc) (hv.symm.trans hh)
  have hhalf' : (⋃ γ, positiveCone (e (rays γ).1) (e (rays γ).2)) = {v | L v ≤ 0} := by
    ext v
    constructor
    · intro hv
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp hv
      have hs : e.symm v ∈ positiveCone (rays γ).1 (rays γ).2 :=
        (mem_positiveCone_linear_iff e.toContinuousLinearMap e.injective _ _ _).mp
          (by
            change e (e.symm v) ∈ positiveCone (e (rays γ).1) (e (rays γ).2)
            rw [e.apply_symm_apply]
            exact hγ)
      exact hhalf.subset (mem_iUnion.mpr ⟨γ, hs⟩)
    · intro hv
      obtain ⟨γ, hγ⟩ := mem_iUnion.mp (hhalf.symm.subset
        (show e.symm v ∈ {x | F.contLinear x ≤ 0} from hv))
      have hs := (mem_positiveCone_linear_iff e.toContinuousLinearMap e.injective
        (rays γ).1 (rays γ).2 (e.symm v)).mpr hγ
      change e (e.symm v) ∈ positiveCone (e (rays γ).1) (e (rays γ).2) at hs
      rw [e.apply_symm_apply] at hs
      exact mem_iUnion.mpr ⟨γ, hs⟩
  have hdisj := linearEquiv_cones_interiors_disjoint e
    (fun γ => (rays γ).1) (fun γ => (rays γ).2)
    (restrictedIncidentCones_interiors_disjoint Γ C o hInv hc f hcompact hmodel hcenter z hz)
  exact finite_halfplane_cone_angles_sum_pi (fun γ => e (rays γ).1) (fun γ => e (rays γ).2)
    L hL (fun γ => closedKleinTangentMap_cross_pos z.val _ _
      (restrictedIncidentRays_cross_pos Γ C o hInv hc f hcompact hmodel hcenter z hz γ))
    hhalf' hdisj
end ActualAngles

end WP.Geometry.HyperbolicModel.ConvexDomain
