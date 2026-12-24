import Papers.WP.Proof.Local.CoreCover.KleinCoreExterior
import Papers.WP.Proof.Local.CutNielsen.ExteriorArea
import Papers.WP.Proof.Local.CutNielsen.CoreContainment
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Geometry
import Papers.WP.Proof.Local.FunnelMover.Frontier

/-! A supporting line of the physical axial hull supplies an exterior
halfplane and its genuine boundary, on the same ambient quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.CosetUnfolding
open WP.V5.Local.BasedCarrier WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.V5.Local.FunnelConfinement

private theorem affine_positive_preconnected (f : ℂ →ᴬ[ℝ] ℝ) :
    IsPreconnected {y : ℍ | 0 < f (klein y)} := by
  convert affine_open_side_preconnected (-f) using 1
  ext y
  simp only [mem_ofPred_eq,ContinuousAffineMap.neg_apply,neg_lt_zero]

private theorem affine_positive_sets_eq {f g : ℂ →ᴬ[ℝ] ℝ}
    (hZero : ∀ y : ℍ, f (klein y) = 0 ↔ g (klein y) = 0)
    {x : ℍ} (hxf : 0 < f (klein x)) (hxg : 0 < g (klein x)) :
    {y : ℍ | 0 < f (klein y)} = {y : ℍ | 0 < g (klein y)} := by
  have hDir {a b : ℂ →ᴬ[ℝ] ℝ}
      (hAB : ∀ y : ℍ, b (klein y) = 0 → a (klein y) = 0)
      (hxa : 0 < a (klein x)) (hxb : 0 < b (klein x)) :
      {y : ℍ | 0 < a (klein y)} ⊆ {y : ℍ | 0 < b (klein y)} := by
    intro y hy
    have hne (z : ℍ) (hz : z ∈ {w : ℍ | 0 < a (klein w)}) : b (klein z) ≠ 0 :=
      fun hz0 => (show 0 < a (klein z) from hz).ne' (hAB z hz0)
    rcases same_strict_sign (affine_positive_preconnected a) (fun z => b (klein z))
      (b.continuous.comp continuous_klein).continuousOn hne x y hxa hy with hp | hn
    · exact hp.2
    · exact (hxb.not_gt hn.1).elim
  exact Subset.antisymm (hDir (fun z => (hZero z).mpr) hxf hxg)
    (hDir (fun z => (hZero z).mp) hxg hxf)

private theorem affine_closed_line_positive_eq_halfplane {f : ℂ →ᴬ[ℝ] ℝ}
    {P : SL(2,ℝ)} (hP : {y : ℍ | f (klein y) = 0} = range (conjugateAxis P))
    {x : ℍ} (hx : 0 < f (klein x)) :
    ∃ sign : ℝ, sign ≠ 0 ∧
      {y : ℍ | 0 < f (klein y)} = {y : ℍ | 0 < sign * (P⁻¹ • y).re} := by
  let g := boundaryAxisAffine P
  have h0 (y : ℍ) : f (klein y) = 0 ↔ g (klein y) = 0 := by
    exact (show y ∈ {z : ℍ | f (klein z) = 0} ↔ _ from
      hP ▸ (boundaryAxisAffine_zero_iff P y).symm)
  rcases lt_or_gt_of_ne (fun h => hx.ne' ((h0 x).mpr h)) with hn | hp
  · refine ⟨-1,by norm_num,?_⟩
    have hNeg : 0 < (-g) (klein x) := by simpa only [ContinuousAffineMap.neg_apply,neg_pos] using hn
    rw [affine_positive_sets_eq (g := -g) (fun y => by
      simpa only [ContinuousAffineMap.neg_apply,neg_eq_zero] using h0 y) hx hNeg]
    ext y
    simp only [mem_ofPred_eq,ContinuousAffineMap.neg_apply,neg_pos,neg_mul,one_mul]
    exact boundaryAffine_neg_iff P y
  · refine ⟨1,one_ne_zero,?_⟩
    rw [affine_positive_sets_eq h0 hx hp]
    ext y
    simp only [mem_ofPred_eq,one_mul]
    exact boundaryAffine_pos_iff P y

private theorem frontier_normalized_halfplane (P : SL(2,ℝ)) {sign : ℝ} (hSign : sign ≠ 0) :
    frontier {y : ℍ | 0 < sign * (P⁻¹ • y).re} = range (conjugateAxis P) := by
  let R : ℍ → ℝ := fun y => (P⁻¹ • y).re
  have hR : Continuous R := by dsimp only [R]; fun_prop
  have hOpen : IsOpenMap R := UpperHalfPlane.isOpenMap_re.comp (Homeomorph.smul P⁻¹).isOpenMap
  have hSide : {y : ℍ | 0 < sign * (P⁻¹ • y).re} = R ⁻¹' {r : ℝ | 0 < sign*r} := rfl
  have hFront : frontier {r : ℝ | 0 < sign*r} = {0} := by
    rcases lt_or_gt_of_ne hSign with hn | hp
    · have h : {r : ℝ | 0 < sign*r} = Iio 0 := by
        ext r
        change 0 < sign*r ↔ r < 0
        exact ⟨fun hu => ((mul_pos_iff.mp hu).resolve_left (fun h => hn.not_gt h.1)).2,
          mul_pos_of_neg_of_neg hn⟩
      rw [h,frontier_Iio]
    · have h : {r : ℝ | 0 < sign*r} = Ioi 0 := by
        ext r
        exact mul_pos_iff_of_pos_left hp
      rw [h,frontier_Ioi]
  rw [hSide,←hOpen.preimage_frontier_eq_frontier_preimage hR,hFront]
  ext y
  change (P⁻¹ • y).re = 0 ↔ y ∈ range (conjugateAxis P)
  exact (frame_axis_iff P y).symm

private theorem coreDomain_deck_image_eq (H : Subgroup PSL2) (g : H) :
    (Homeomorph.smul (g : PSL2)) '' coreDomain H = coreDomain H := by
  have hInv (d : H) (y : ℍ) (hy : y ∈ coreDomain H) : (d : PSL2) • y ∈ coreDomain H :=
    WP.V5.Stage1.CarrierHull.hull_map_mem (axialUnion H) (fun z => (d : PSL2) • z)
      (isometry_smul ℍ (d : PSL2)) (WP.V5.Stage1.FGCore.axialUnion_invariant H d) hy
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact hInv g y hy
  · intro y hy
    exact ⟨(g⁻¹ : H) • y,hInv g⁻¹ y hy,by
      change (g : PSL2) • (g : PSL2)⁻¹ • y = y
      rw [smul_inv_smul]⟩

private theorem supporting_positive_eq_component (K : Set ℍ) (f : ℂ →ᴬ[ℝ] ℝ)
    (hK : ∀ y ∈ K, f (klein y) ≤ 0) (hZero : {y : ℍ | f (klein y) = 0} ⊆ K)
    {x : ℍ} (hx : 0 < f (klein x)) :
    connectedComponentIn Kᶜ x = {y : ℍ | 0 < f (klein y)} := by
  have hOut : {y : ℍ | 0 < f (klein y)} ⊆ Kᶜ :=
    fun y hy h => (hK y h).not_gt hy
  have hxK : x ∈ Kᶜ := hOut hx
  have hne (y : ℍ) (hy : y ∈ connectedComponentIn Kᶜ x) : f (klein y) ≠ 0 :=
    fun hy0 => connectedComponentIn_subset _ _ hy (hZero hy0)
  apply Subset.antisymm
  · intro z hz
    rcases same_strict_sign isPreconnected_connectedComponentIn (fun y => f (klein y))
      (f.continuous.comp continuous_klein).continuousOn hne x z
      (mem_connectedComponentIn hxK) hz with hp | hn
    · exact hp.2
    · exact (hx.not_gt hn.1).elim
  · exact (affine_positive_preconnected f).subset_connectedComponentIn hx hOut

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (c : Vertex Gamma cut)

/-- Any complete true supporting line of the actual component core
rules out a point of the cut chamber on its exterior side. -/
theorem no_cut_chamber_point_beyond_core_support (hs : IsSimpleCut Gamma cut)
    (QG : QuotientGeometrySpecification Gamma) (hCo : IsCofinite Gamma)
    (f : ℂ →ᴬ[ℝ] ℝ) (P : SL(2,ℝ))
    (hNeg : ∀ y ∈ coreDomain (componentSurface Gamma cut c).val.group, f (klein y) ≤ 0)
    (hP : {y : ℍ | f (klein y) = 0} = range (conjugateAxis P))
    (hPSub : range (conjugateAxis P) ⊆ coreDomain (componentSurface Gamma cut c).val.group)
    {x : ℍ} (hx : x ∈ componentClosure Gamma cut c) (hxF : 0 < f (klein x)) : False := by
  let K := coreDomain (componentSurface Gamma cut c).val.group
  let C := componentClosure Gamma cut c
  let D := {y : ℍ | 0 < f (klein y)}
  have hSubK : D ⊆ Kᶜ := fun y hy h => (hNeg y h).not_gt hy
  have hFront := componentClosure_frontier_subset_core Gamma cut c hs
  have hC : IsClosed C := isClosed_closure
  have hAvoid (y : ℍ) (hy : y ∈ D) : y ∉ frontier C := fun h => hSubK hy (hFront h)
  have hCover : D ⊆ interior C ∪ Cᶜ := by
    intro y hy
    by_cases h : y ∈ C
    · exact Or.inl (by_contra fun hn => hAvoid y hy (by
        rw [frontier,hC.closure_eq]
        exact ⟨h,hn⟩))
    · exact Or.inr h
  have hDis : Disjoint (interior C) Cᶜ := disjoint_left.mpr
    fun _ a b => b (interior_subset a)
  have hxInt : x ∈ interior C := (hCover hxF).resolve_right (fun h => h hx)
  have hDInt : D ⊆ interior C := (affine_positive_preconnected f).subset_left_of_subset_union
    isOpen_interior hC.isOpen_compl hDis hCover ⟨x,hxF,hxInt⟩
  have hReg : D ⊆ componentRegion Gamma cut c := by
    rwa [(Complement.Classical.cut_component_geometry Gamma cut hs c).2] at hDInt
  obtain ⟨sign,hSign,hSide⟩ := affine_closed_line_positive_eq_halfplane hP hxF
  change D = {y : ℍ | 0 < sign * (P⁻¹ • y).re} at hSide
  have hDF : frontier D = range (conjugateAxis P) :=
    hSide.symm ▸ frontier_normalized_halfplane P hSign
  have hComp (y : ℍ) (hy : y ∈ D) : connectedComponentIn Kᶜ y = D :=
    supporting_positive_eq_component K f hNeg (hP.symm ▸ hPSub) hy
  have hLine (g : Deck Gamma) (y : ℍ) (hy : y ∈ D) (hgy : (g : PSL2) • y ∈ D)
      (t : ℝ) : (g : PSL2) • conjugateAxis P t ∈ range (conjugateAxis P) := by
    have hg : g ∈ componentStabilizer Gamma cut c :=
      mem_componentStabilizer_of_point Gamma cut c g y (hReg hy) (hReg hgy)
    let d := subgroupDeckEquiv Gamma (componentStabilizer Gamma cut c) ⟨g,hg⟩
    have hd : (d : PSL2) = (g : PSL2) := rfl
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul (g : PSL2)
    have heK : e '' K = K := by
      change (Homeomorph.smul (g : PSL2)) '' K = K
      rw [←hd]
      exact coreDomain_deck_image_eq _ d
    have heOut : e '' Kᶜ = Kᶜ := by rw [e.image_compl,heK]
    have heD := e.image_connectedComponentIn (hSubK hy)
    have hgy' : e y ∈ D := hgy
    rw [hComp y hy,heOut,hComp _ hgy'] at heD
    have hF := e.image_frontier D
    rw [heD,hDF] at hF
    exact hF ▸ mem_image_of_mem e (mem_range_self t)
  have hA := halfplane_projected_area_eq_top Gamma QG P sign hSign
    (by rw [←hSide]; exact hLine)
  have hMono : area Gamma (projection Gamma '' D) ≤ area Gamma univ := measure_mono (subset_univ _)
  rw [hSide,hA] at hMono
  exact hCo.2 (top_le_iff.mp hMono)

end WP.V5.Local.CutNielsen
