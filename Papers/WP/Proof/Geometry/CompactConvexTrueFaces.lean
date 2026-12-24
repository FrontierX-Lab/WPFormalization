import Papers.WP.Proof.Geometry.ActualCompactConvexRelativeTwoCell
import Papers.WP.Proof.Geometry.AffineFrontierSegments
import Papers.WP.Proof.Geometry.KleinMobiusFormula
import Mathlib.Analysis.Convex.Strict.Extreme

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

/-- The real numerator of the actual inverse-frame Klein action is an affine line equation. -/
def boundaryAxisAffine (P : SL(2, ℝ)) : ℂ →ᴬ[ℝ] ℝ :=
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
  ContinuousAffineMap.const ℝ ℂ (2 * g 0 0 * g 1 0 + 2 * g 0 1 * g 1 1) +
    (2 * (g 0 0 * g 1 1 + g 0 1 * g 1 0)) • Complex.reCLM.toContinuousAffineMap +
    (2 * g 0 0 * g 1 0 - 2 * g 0 1 * g 1 1) • Complex.imCLM.toContinuousAffineMap

lemma boundaryAxisAffine_numerator (P : SL(2, ℝ)) (w : ℂ) :
    boundaryAxisAffine P w =
      (kleinActionNumer (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) w).re := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
  change (2 * g 0 0 * g 1 0 + 2 * g 0 1 * g 1 1) +
    (2 * (g 0 0 * g 1 1 + g 0 1 * g 1 0)) * w.re +
    (2 * g 0 0 * g 1 0 - 2 * g 0 1 * g 1 1) * w.im = _
  dsimp only [kleinActionNumer]
  ring

/-- The affine zero condition is exactly the original complete geodesic, at all actual H2 points. -/
lemma boundaryAxisAffine_zero_iff (P : SL(2, ℝ)) (z : ℍ) :
    boundaryAxisAffine P (klein z) = 0 ↔ z ∈ range (conjugateAxis P) := by
  rw [boundaryAxisAffine_numerator, kleinActionNumer_klein, Complex.smul_re, smul_eq_mul]
  have hpos : 0 < 2 * mobiusEnergy (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) z / kleinDenom z :=
    div_pos (mul_pos (by norm_num) (mobiusEnergy_pos _ _)) (kleinDenom_pos z)
  rw [mul_eq_zero, or_iff_right hpos.ne']
  have he : (klein (P⁻¹ • z)).re = 0 ↔ (P⁻¹ • z).re = 0 := by
    change 2 * (P⁻¹ • z).re / kleinDenom (P⁻¹ • z) = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left (kleinDenom_pos _).ne', mul_eq_zero]
    norm_num
  change (klein (P⁻¹ • z)).re = 0 ↔ _
  rw [he, ← Axial.Uniqueness.mem_range_axis_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simpa only [conjugateAxis, smul_inv_smul] using congrArg (fun w : ℍ => P • w) ht
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp only [conjugateAxis, inv_smul_smul]⟩

/-- A convex set cannot cross an affine hyperplane which misses its interior. -/
lemma affine_nonpos_of_no_interior_zero (S : Set ℂ) (hS : Convex ℝ S)
    (c : ℂ) (hc : c ∈ interior S) (f : ℂ →ᴬ[ℝ] ℝ) (hfc : f c < 0)
    (hz : ∀ x ∈ interior S, f x ≠ 0) : ∀ x ∈ S, f x ≤ 0 := by
  intro x hx
  by_contra hn
  have hfx : 0 < f x := lt_of_not_ge hn
  let t := -f c / (f x - f c)
  have hd : 0 < f x - f c := by linarith only [hfc, hfx]
  have ht : 0 < t := div_pos (neg_pos.mpr hfc) hd
  have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith only [hfx])
  have hmem : AffineMap.lineMap c x t ∈ interior S :=
    hS.openSegment_interior_self_subset_interior hc hx (lineMap_mem_openSegment ℝ c x ⟨ht, ht1⟩)
  apply hz _ hmem
  rw [ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  dsimp only [t]
  field_simp
  ring

/-- Finite global supporting halfspaces are recovered from the full actual frontier cover. -/
lemma eq_affineRegion_of_frontier_zero_cover {ι : Type*} [Finite ι]
    (S : Set ℂ) (hc : IsClosed S) (c : ℂ) (hcin : c ∈ interior S)
    (f : ι → ℂ →ᴬ[ℝ] ℝ) (hfc : ∀ i, f i c < 0)
    (hsub : S ⊆ affineRegion f) (hcover : ∀ x ∈ frontier S, ∃ i, f i x = 0) :
    S = affineRegion f := by
  let T := affineRegion f
  have hcT : c ∈ interior T := interior_mono hsub hcin
  have hdis : Disjoint (frontier (interior S)) (interior T) := by
    apply disjoint_left.mpr
    intro x hx hxT
    obtain ⟨i, hi⟩ := hcover x (frontier_interior_subset hx)
    have hlin : (f i).contLinear ≠ 0 := by
      intro he
      have hh := (f i).contLinear_map_vsub c x
      rw [he] at hh
      change 0 = f i c - f i x at hh
      linarith only [hh, hi, hfc i]
    have hxreg : x ∈ affineRegion f := interior_subset hxT
    have hxfront := affineContact_subset_frontier f i hlin ⟨hxreg, hi⟩
    exact disjoint_interior_frontier.le_bot ⟨hxT, hxfront⟩
  have hcl := isClopen_preimage_val isOpen_interior hdis
  have hconn : IsPreconnected (interior T) := (convex_affineRegion f).interior.isPreconnected
  have : PreconnectedSpace (interior T) := Subtype.preconnectedSpace hconn
  have hu := hcl.eq_univ ⟨⟨c, hcT⟩, hcin⟩
  have hInt : interior T ⊆ interior S := by
    intro x hx
    have hh : (⟨x, hx⟩ : interior T) ∈ (Subtype.val ⁻¹' interior S) := by rw [hu]; trivial
    exact hh
  apply subset_antisymm hsub
  intro x hx
  have hclosure := (convex_affineRegion f).closure_interior_eq_closure_of_nonempty_interior
    ⟨c, hcT⟩
  have hxcl : x ∈ closure (interior T) := hclosure.symm ▸ subset_closure hx
  exact (closure_minimal interior_subset hc) ((closure_mono hInt) hxcl)


lemma klein_chart_openEmbedding : IsOpenEmbedding klein := by
  change IsOpenEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
  exact isOpen_ball.isOpenEmbedding_subtypeVal.comp kleinHomeomorph.isOpenEmbedding

lemma preimage_interior_klein_image (A : Set ℍ) :
    klein ⁻¹' interior (klein '' A) = interior A := by
  rw [klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    klein_chart_openEmbedding.continuous]
  exact congrArg interior (Set.preimage_image_eq _ klein_injective)

lemma preimage_frontier_klein_image (A : Set ℍ) :
    klein ⁻¹' frontier (klein '' A) = frontier A := by
  rw [klein_chart_openEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
    klein_chart_openEmbedding.continuous]
  exact congrArg frontier (Set.preimage_image_eq _ klein_injective)

/-- Orientation is chosen from the actual internal center, never from a proposed polygon. -/
def centerOrientedAffine (f : ℂ →ᴬ[ℝ] ℝ) (c : ℂ) : ℂ →ᴬ[ℝ] ℝ :=
  if f c < 0 then f else -f

lemma centerOrientedAffine_zero (f : ℂ →ᴬ[ℝ] ℝ) (c x : ℂ) :
    centerOrientedAffine f c x = 0 ↔ f x = 0 := by
  classical
  unfold centerOrientedAffine
  split_ifs <;> simp

lemma centerOrientedAffine_neg (f : ℂ →ᴬ[ℝ] ℝ) (c : ℂ) (hc : f c ≠ 0) :
    centerOrientedAffine f c c < 0 := by
  classical
  unfold centerOrientedAffine
  split_ifs with h
  · exact h
  · change -f c < 0
    exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hc))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma boundaryAffine_no_zero_interior (P : SL(2, ℝ))
    (hP : range (conjugateAxis P) ⊆ frontier C) :
    ∀ x ∈ interior (klein '' fundamentalDomain Γ C o), boundaryAxisAffine P x ≠ 0 := by
  intro x hx hzero
  obtain ⟨z, _, rfl⟩ := interior_subset hx
  have hzI : z ∈ interior (fundamentalDomain Γ C o) := by
    rw [← preimage_interior_klein_image]
    exact hx
  have hzF := hP ((boundaryAxisAffine_zero_iff P z).mp hzero)
  exact disjoint_interior_frontier.le_bot ⟨interior_mono inter_subset_right hzI, hzF⟩

lemma boundaryAffine_support (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    centerOrientedAffine (boundaryAxisAffine P) (klein o) (klein o) < 0 ∧
      ∀ x ∈ klein '' fundamentalDomain Γ C o,
        centerOrientedAffine (boundaryAxisAffine P) (klein o) x ≤ 0 := by
  have hoK := center_interior_fundamentalDomain Γ C o ho
  have hoS : klein o ∈ interior (klein '' fundamentalDomain Γ C o) := by
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rwa [preimage_interior_klein_image]
  have hne := boundaryAffine_no_zero_interior Γ C o P hP _ hoS
  have hneg := centerOrientedAffine_neg (boundaryAxisAffine P) (klein o) hne
  refine ⟨hneg, affine_nonpos_of_no_interior_zero _
    (fundamentalDomain_klein_convex Γ C o hconv) _ hoS _ hneg ?_⟩
  intro x hx hz
  exact boundaryAffine_no_zero_interior Γ C o P hP x hx
    ((centerOrientedAffine_zero _ _ _).mp hz)

/-- Every compact actual K is an honest full-plane finite affine halfspace intersection. -/
theorem exists_fundamental_affine_region (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)), 1 ∉ G ∧
      fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
      ∃ f : (G ⊕ P) → ℂ →ᴬ[ℝ] ℝ,
        klein '' fundamentalDomain Γ C o = affineRegion f ∧
        ∀ i, f i (klein o) < 0 := by
  classical
  obtain ⟨G, P, hG, hcut, hP, hsupport⟩ :=
    exists_fundamental_finite_frontier_support Γ C o hInv hc hconv ho hgeo hQ
  let f : (G ⊕ P) → ℂ →ᴬ[ℝ] ℝ := fun i => match i with
    | .inl g => kleinComparisonAffine o ((g : Γ) • o)
    | .inr p => centerOrientedAffine (boundaryAxisAffine p) (klein o)
  have hstrict (i : G ⊕ P) : f i (klein o) < 0 := by
    cases i with
    | inl g =>
      have hg : (g : Γ) ≠ 1 := fun he => hG (he ▸ g.property)
      have hle : kleinDistanceForm o ((g : Γ) • o) (klein o) ≤ 0 :=
        (dist_le_iff_klein_halfplane o _ o).mp (by simp only [dist_self]; positivity)
      apply lt_of_le_of_ne hle
      intro hz
      have hd := (dist_eq_iff_kleinDistanceForm_zero o ((g : Γ) • o) o).mpr hz
      have hfix : (g : Γ) • o = o := dist_eq_zero.mp
        (by simpa only [dist_self, dist_comm] using hd.symm)
      exact hg (IsCancelSMul.eq_one_of_smul hfix)
    | inr p => exact (boundaryAffine_support Γ C o hconv ho p (hP p p.property)).1
  have hsub : klein '' fundamentalDomain Γ C o ⊆ affineRegion f := by
    rintro x ⟨z, hz, rfl⟩ i
    cases i with
    | inl g => exact (dist_le_iff_klein_halfplane o ((g : Γ) • o) z).mp (hz.1 g)
    | inr p => exact (boundaryAffine_support Γ C o hconv ho p (hP p p.property)).2 _ ⟨z, hz, rfl⟩
  have hK := fundamentalDomain_compact Γ C o hInv hQ
  have hSclosed : IsClosed (klein '' fundamentalDomain Γ C o) :=
    (hK.image continuous_klein).isClosed
  have hoc : klein o ∈ interior (klein '' fundamentalDomain Γ C o) := by
    change o ∈ klein ⁻¹' interior (klein '' fundamentalDomain Γ C o)
    rw [preimage_interior_klein_image]
    exact center_interior_fundamentalDomain Γ C o ho
  refine ⟨G, P, hG, hcut, f,
    eq_affineRegion_of_frontier_zero_cover _ hSclosed (klein o) hoc f hstrict hsub ?_, hstrict⟩
  intro x hx
  obtain ⟨z, _, rfl⟩ := (frontier_subset_iff_isClosed.mpr hSclosed) hx
  have hzF : z ∈ frontier (fundamentalDomain Γ C o) := by
    rwa [← preimage_frontier_klein_image]
  rcases hsupport hzF with hzG | hzP
  · obtain ⟨g, hg⟩ := mem_iUnion.mp hzG
    obtain ⟨hgG, _, hz⟩ := mem_iUnion.mp hg
    exact ⟨.inl ⟨g, hgG⟩, (dist_eq_iff_kleinDistanceForm_zero o _ z).mp hz⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.mp hzP
    obtain ⟨hpP, _, hz⟩ := mem_iUnion.mp hp
    exact ⟨.inr ⟨p, hpP⟩, (centerOrientedAffine_zero _ _ _).mpr
      ((boundaryAxisAffine_zero_iff p z).mpr hz)⟩


section TrueFaces
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)

/-- A finite set of actual face subsets: duplicates are identified as sets, and isolated
contacts are excluded rather than reinterpreted as edges. -/
def trueFaceSets : Finset (Set ℂ) := by
  classical
  exact (Finset.univ.filter fun i => (f i).contLinear ≠ 0 ∧
    (affineContact f i).Nontrivial).image (affineContact f)

abbrev TrueFace := ↥(trueFaceSets f)

lemma trueFace_rep_exists (e : TrueFace f) :
    ∃ i, (f i).contLinear ≠ 0 ∧ (affineContact f i).Nontrivial ∧ affineContact f i = e.val := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp e.property
  have hh := (Finset.mem_filter.mp hi).2
  exact ⟨i, hh.1, hh.2, he⟩

def trueFaceRep (e : TrueFace f) : ι := (trueFace_rep_exists f e).choose

lemma trueFaceRep_spec (e : TrueFace f) :
    (f (trueFaceRep f e)).contLinear ≠ 0 ∧
      (affineContact f (trueFaceRep f e)).Nontrivial ∧
      affineContact f (trueFaceRep f e) = e.val :=
  (trueFace_rep_exists f e).choose_spec

lemma trueFace_endpoints_exist (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) :
    ∃ a b : ℂ, a ≠ b ∧ a ∈ (affineRegion f).extremePoints ℝ ∧
      b ∈ (affineRegion f).extremePoints ℝ ∧ e.val = segment ℝ a b := by
  have hh := trueFaceRep_spec f e
  obtain ⟨a, b, ha, hb, he⟩ := exists_affineContact_segment f hcompact _ hh.1 hh.2.1.nonempty
  refine ⟨a, b, ?_, ha, hb, hh.2.2.symm.trans he⟩
  intro hab
  obtain ⟨x, hx, y, hy, hxy⟩ := hh.2.1
  rw [he, hab, segment_same] at hx hy
  exact hxy ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm)

def faceStart (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) : ℂ :=
  (trueFace_endpoints_exist f hcompact e).choose

def faceFinish (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) : ℂ :=
  (trueFace_endpoints_exist f hcompact e).choose_spec.choose

lemma face_endpoints_spec (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) :
    faceStart f hcompact e ≠ faceFinish f hcompact e ∧
      faceStart f hcompact e ∈ (affineRegion f).extremePoints ℝ ∧
      faceFinish f hcompact e ∈ (affineRegion f).extremePoints ℝ ∧
      e.val = segment ℝ (faceStart f hcompact e) (faceFinish f hcompact e) :=
  (trueFace_endpoints_exist f hcompact e).choose_spec.choose_spec

def faceOpen (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) : Set ℂ :=
  openSegment ℝ (faceStart f hcompact e) (faceFinish f hcompact e)

lemma face_isExtreme (e : TrueFace f) : IsExtreme ℝ (affineRegion f) e.val := by
  rw [← (trueFaceRep_spec f e).2.2]
  exact isExtreme_affineContact f _

lemma face_convex (e : TrueFace f) : Convex ℝ e.val := by
  rw [← (trueFaceRep_spec f e).2.2]
  exact convex_affineContact f _

lemma face_subset_frontier (e : TrueFace f) : e.val ⊆ frontier (affineRegion f) := by
  rw [← (trueFaceRep_spec f e).2.2]
  exact affineContact_subset_frontier f _ (trueFaceRep_spec f e).1

lemma faceOpen_subset (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) :
    faceOpen f hcompact e ⊆ e.val := by
  rw [(face_endpoints_spec f hcompact e).2.2.2]
  exact openSegment_subset_segment ℝ _ _

lemma faceOpen_avoids_extremes (hcompact : IsCompact (affineRegion f)) (e : TrueFace f) :
    Disjoint (faceOpen f hcompact e) ((affineRegion f).extremePoints ℝ) :=
  openSegment_disjoint_extremes _ (face_endpoints_spec f hcompact e).2.1.1
    (face_endpoints_spec f hcompact e).2.2.1.1 (face_endpoints_spec f hcompact e).1

lemma face_subset_of_open_meet (hcompact : IsCompact (affineRegion f)) (e d : TrueFace f)
    (hne : (e.val ∩ faceOpen f hcompact d).Nonempty) : d.val ⊆ e.val := by
  obtain ⟨x, hxE, hxD⟩ := hne
  have hD := face_endpoints_spec f hcompact d
  have ha := (face_isExtreme f e).left_mem_of_mem_openSegment hD.2.1.1 hD.2.2.1.1 hxE hxD
  have hb := (face_isExtreme f e).right_mem_of_mem_openSegment hD.2.1.1 hD.2.2.1.1 hxE hxD
  rw [hD.2.2.2]
  exact (face_convex f e).segment_subset ha hb

lemma faceOpen_disjoint (hcompact : IsCompact (affineRegion f)) (e d : TrueFace f)
    (hed : e ≠ d) : Disjoint (faceOpen f hcompact e) (faceOpen f hcompact d) := by
  apply disjoint_left.mpr
  intro x hxE hxD
  have hde := face_subset_of_open_meet f hcompact e d
    ⟨x, faceOpen_subset f hcompact e hxE, hxD⟩
  have hed' := face_subset_of_open_meet f hcompact d e
    ⟨x, faceOpen_subset f hcompact d hxD, hxE⟩
  exact hed (Subtype.ext (Subset.antisymm hed' hde))

/-- Every actual extreme point or open nondegenerate face is retained, and every singleton
contact is absorbed into the actual extreme set rather than counted as an edge. -/
theorem true_faces_frontier_cover (hcompact : IsCompact (affineRegion f)) :
    frontier (affineRegion f) = (affineRegion f).extremePoints ℝ ∪
      ⋃ e : TrueFace f, faceOpen f hcompact e := by
  classical
  obtain ⟨J, a, b, hcover, hJ⟩ := exists_finite_affine_frontier_cover f hcompact
  apply subset_antisymm
  · intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover ▸ hx)
    by_cases hab : a j = b j
    · left
      rw [hab, segment_same] at hxj
      exact (mem_singleton_iff.mp hxj) ▸ (hJ j).2.2.2.1
    · have hn : (affineContact f j).Nontrivial := by
        rw [(hJ j).2.1]
        exact ⟨a j, left_mem_segment ℝ _ _, b j, right_mem_segment ℝ _ _, hab⟩
      have hm : affineContact f j ∈ trueFaceSets f := by
        apply Finset.mem_image.mpr
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hJ j).1, hn⟩, rfl⟩
      let e : TrueFace f := ⟨affineContact f j, hm⟩
      have hxe : x ∈ e.val := by change x ∈ affineContact f j; rwa [(hJ j).2.1]
      rw [(face_endpoints_spec f hcompact e).2.2.2, ← insert_endpoints_openSegment] at hxe
      rcases hxe with hxa | hxb | hxo
      · exact Or.inl (hxa ▸ (face_endpoints_spec f hcompact e).2.1)
      · exact Or.inl (hxb ▸ (face_endpoints_spec f hcompact e).2.2.1)
      · exact Or.inr (mem_iUnion.mpr ⟨e, hxo⟩)
  · intro x hx
    rcases hx with hx | hx
    · apply (mem_frontier_iff_notMem_interior hx.1).mpr
      intro hi
      exact (disjoint_interior_extremePoints (affineRegion f)).le_bot ⟨hi, hx⟩
    · obtain ⟨e, he⟩ := mem_iUnion.mp hx
      exact face_subset_frontier f e (faceOpen_subset f hcompact e he)

end TrueFaces


/-- Normal compact-domain data construct the genuine finite extreme vertices and all
nondegenerate actual faces; no finite-geometry object is a new input. -/
theorem exists_fundamental_true_faces (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ (G : Finset Γ) (P : Finset SL(2, ℝ)) (f : (G ⊕ P) → ℂ →ᴬ[ℝ] ℝ),
      ∃ hcompact : IsCompact (affineRegion f), ∃ V : Finset ℂ,
        1 ∉ G ∧ fundamentalDomain Γ C o = C ∩ finiteDirichletRegion Γ o G ∧
        klein '' fundamentalDomain Γ C o = affineRegion f ∧
        (∀ i, f i (klein o) < 0) ∧
        (V : Set ℂ) = (klein '' fundamentalDomain Γ C o).extremePoints ℝ ∧
        convexHull ℝ (V : Set ℂ) = klein '' fundamentalDomain Γ C o ∧
        frontier (klein '' fundamentalDomain Γ C o) = (V : Set ℂ) ∪
          ⋃ e : TrueFace f, faceOpen f hcompact e ∧
        (∀ e : TrueFace f, faceStart f hcompact e ≠ faceFinish f hcompact e ∧
          faceStart f hcompact e ∈ V ∧ faceFinish f hcompact e ∈ V ∧
          e.val = segment ℝ (faceStart f hcompact e) (faceFinish f hcompact e)) ∧
        ∀ e d : TrueFace f, e ≠ d →
          Disjoint (faceOpen f hcompact e) (faceOpen f hcompact d) := by
  classical
  obtain ⟨G, P, hG, hcut, f, he, hstrict⟩ :=
    exists_fundamental_affine_region Γ C o hInv hc hconv ho hgeo hQ
  have hcompact : IsCompact (affineRegion f) :=
    he ▸ (fundamentalDomain_compact Γ C o hInv hQ).image continuous_klein
  let V := affineVertices f
  refine ⟨G, P, f, hcompact, V, hG, hcut, he, hstrict, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact coe_affineVertices f
  · rw [he]
    exact convexHull_affineVertices f hcompact
  · rw [he, coe_affineVertices]
    exact true_faces_frontier_cover f hcompact
  · intro e
    have hh := face_endpoints_spec f hcompact e
    refine ⟨hh.1, ?_, ?_, hh.2.2.2⟩
    · change faceStart f hcompact e ∈ (V : Set ℂ)
      rw [coe_affineVertices]
      exact hh.2.1
    · change faceFinish f hcompact e ∈ (V : Set ℂ)
      rw [coe_affineVertices]
      exact hh.2.2.1
  · exact faceOpen_disjoint f hcompact

end WP.Geometry.HyperbolicModel.ConvexDomain
