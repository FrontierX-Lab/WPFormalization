import Papers.WP.Proof.Geometry.CompactConvexRestrictedArea
import Papers.WP.Proof.Geometry.ActualDirichletStrictCycle

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Real _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.PlanarVertices
open WP.Geometry.PlanarRays WP.Geometry.CircularSectors WP.Geometry.CyclicBoundary
open WP.Geometry.EuclideanConvexFan

section Affine
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))
include hc

include hcompact in
lemma three_le_affineVertices : 3 ≤ (affineVertices f).card := by
  apply three_le_card_of_hull_interior (affineVertices f) c
  rwa [convexHull_affineVertices f hcompact]

lemma affineVertexArguments_injOn :
    InjOn (fun w : ℂ => (w - c).arg) (affineVertices f : Set ℂ) := by
  rw [coe_affineVertices]
  exact arg_injOn_extremePoints _ c hc

def affineVertexEnumeration : Fin (affineVertices f).card ≃ affineVertices f :=
  increasingEnumeration _ (fun w : ℂ => (w - c).arg) (affineVertexArguments_injOn f c hc)

def orderedAffineVertex (i : Fin (affineVertices f).card) : ℂ := affineVertexEnumeration f c hc i

lemma orderedAffineVertex_arg_strictMono :
    StrictMono (fun i => (orderedAffineVertex f c hc i - c).arg) :=
  increasingEnumeration_strictMono _ _ (affineVertexArguments_injOn f c hc)

lemma orderedAffineVertex_injective : Function.Injective (orderedAffineVertex f c hc) :=
  increasingEnumeration_injective _ _ (affineVertexArguments_injOn f c hc)

lemma orderedAffineVertex_range : range (orderedAffineVertex f c hc) = (affineVertices f : Set ℂ) :=
  increasingEnumeration_range _ _ (affineVertexArguments_injOn f c hc)

lemma orderedAffineVertex_extreme (i : Fin (affineVertices f).card) :
    orderedAffineVertex f c hc i ∈ (affineRegion f).extremePoints ℝ := by
  rw [← coe_affineVertices]
  exact (affineVertexEnumeration f c hc i).property

lemma orderedAffineVertex_ne_center (i : Fin (affineVertices f).card) :
    orderedAffineVertex f c hc i - c ≠ 0 :=
  sub_ne_zero.mpr (extreme_ne_interior_center _ c hc (orderedAffineVertex_extreme f c hc i))

include hcompact in
lemma orderedAffineVertex_adjacent_ne (i : Fin (affineVertices f).card) :
    orderedAffineVertex f c hc i ≠
      orderedAffineVertex f c hc (finRotate (affineVertices f).card i) := by
  have hn : 1 < (affineVertices f).card := by have := three_le_affineVertices f hcompact c hc; omega
  let : NeZero (affineVertices f).card := ⟨by omega⟩
  intro heq
  have hi := orderedAffineVertex_injective f c hc heq
  rw [finRotate_apply] at hi
  have hone : (1 : Fin (affineVertices f).card) = 0 :=
    add_left_cancel (show i + 1 = i + 0 by simpa only [add_zero] using hi.symm)
  have hv := congrArg Fin.val hone
  change 1 % (affineVertices f).card = 0 at hv
  rw [Nat.mod_eq_of_lt hn] at hv
  omega

include hcompact in
/-- True cyclic angular gaps are below pi, proved from the actual interior hull. -/
lemma orderedAffineVertex_gap_im_pos (i : Fin (affineVertices f).card) :
    0 < ((orderedAffineVertex f c hc (finRotate (affineVertices f).card i) - c) /
      (orderedAffineVertex f c hc i - c)).im := by
  let p := orderedAffineVertex f c hc
  let j := finRotate (affineVertices f).card i
  have ha0 : p i - c ≠ 0 := orderedAffineVertex_ne_center f c hc i
  have hb0 : p j - c ≠ 0 := orderedAffineVertex_ne_center f c hc j
  have hij : i ≠ j := by
    intro he
    exact orderedAffineVertex_adjacent_ne f hcompact c hc i (congrArg p he)
  have hk : StrictMono (fun r => (p r - c).arg) := orderedAffineVertex_arg_strictMono f c hc
  have hargs : (p i - c).arg ≠ (p j - c).arg := hk.injective.ne hij
  by_contra! hn
  have hrevIm : 0 ≤ ((p i - c) / (p j - c)).im := by
    have he : (p i - c) / (p j - c) = ((p j - c) / (p i - c))⁻¹ := by rw [inv_div]
    rw [he, Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr hn) (Complex.normSq_nonneg _)
  have hrevArg := arg_div_pos_of_im_nonneg (p i - c) (p j - c) ha0 hb0 hargs hrevIm
  obtain ⟨v, hv, hvneg⟩ := exists_vertex_rotated_im_neg (affineVertices f) c
    ((by rwa [convexHull_affineVertices f hcompact])) (p j - c) hb0
  have hvRange : v ∈ Set.range p := by
    rw [orderedAffineVertex_range]
    exact hv
  obtain ⟨r, hr⟩ := hvRange
  have hv0 : v - c ≠ 0 := by rw [← hr]; exact orderedAffineVertex_ne_center f c hc r
  have hgap : v - c ∈ principalCircularInterval (p i - c) (p j - c) →
      (v - c).arg = (p i - c).arg ∨ (v - c).arg = (p j - c).arg := by
    intro hsector
    have hm : if (p i - c).arg ≤ (p j - c).arg then
        (p i - c).arg ≤ (p r - c).arg ∧ (p r - c).arg ≤ (p j - c).arg
        else (p i - c).arg ≤ (p r - c).arg ∨ (p r - c).arg ≤ (p j - c).arg := by
      change (if _ then _ else _) at hsector
      rw [← hr] at hsector
      exact hsector
    have he := next_circular_interval_endpoints
      (by have := three_le_affineVertices f hcompact c hc; omega)
      (fun r => (p r - c).arg) hk i r hm
    rcases he with he | he
    · left; rw [← hr, he]
    · right; rw [← hr, he]
  have hreverse := reverse_interval_of_forward_exclusion (p i - c) (p j - c) (v - c) hargs hgap
  have hsector := (weakSector_iff_principal_of_arg_pos (p j - c) (p i - c) (v - c)
    hb0 ha0 hv0 hrevArg).mpr hreverse
  exact hvneg.not_ge (Complex.arg_nonneg_iff.mp hsector.1)


include hcompact in
lemma orderedAffineVertex_edge_nonpos (i : Fin (affineVertices f).card) (x : ℂ)
    (hx : x ∈ affineVertices f) :
    neighbourEdgeAffine c (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) x ≤ 0 := by
  let p := orderedAffineVertex f c hc
  let j := finRotate (affineVertices f).card i
  let u := (p j - c) / (p i - c)
  let v := (x - c) / (p i - c)
  let s := (v.re * u.im - v.im * u.re) / u.im
  let t := v.im / u.im
  have hu : 0 < u.im := orderedAffineVertex_gap_im_pos f hcompact c hc i
  have ha0 : p i - c ≠ 0 := orderedAffineVertex_ne_center f c hc i
  have hb0 : p j - c ≠ 0 := orderedAffineVertex_ne_center f c hc j
  have hc : c ∈ interior (affineRegion f) := hc
  have hae := orderedAffineVertex_extreme f c hc i
  have hbe := orderedAffineVertex_extreme f c hc j
  have hxe := (show x ∈ (affineRegion f).extremePoints ℝ by rwa [← coe_affineVertices])
  have hx0 : x - c ≠ 0 := sub_ne_zero.mpr (extreme_ne_interior_center _ c hc hxe)
  have hrep : x - c = s • (p i - c) + t • (p j - c) :=
    centre_basis_decomposition c (p i) (p j) x ha0 hu.ne'
  have hvalue : neighbourEdgeAffine c (p i) (p j) x = u.im * (s + t - 1) := by
    rw [neighbourEdgeAffine_apply, normalizedEdgeValue_coefficients _ _ hu.ne']
  by_contra! hpos
  have hsum : 1 < s + t := by
    have hh : 0 < u.im * (s + t - 1) := by simpa only [← hvalue] using hpos
    have hp := (mul_pos_iff_of_pos_left hu).mp hh
    linarith
  have hst := positive_coefficients_of_sum_gt_one _ (convex_affineRegion f)
    c hc hae hbe hxe.1 s t hrep hsum
  have hcone : x - c ∈ positiveCone (p i - c) (p j - c) := ⟨s, t, hst.1.le, hst.2.le, hrep⟩
  have hsector := (mem_properCircularSector_iff_positiveCone _ _ _ ha0 hx0 hu).mpr hcone
  have hcircle := (properSector_iff_principalCircularInterval _ _ _ ha0 hb0 hx0 hu).mp hsector
  have hxRange : x ∈ Set.range p := by rw [orderedAffineVertex_range]; exact hx
  obtain ⟨r, hr⟩ := hxRange
  have hbetween : if (p i - c).arg ≤ (p j - c).arg then
      (p i - c).arg ≤ (p r - c).arg ∧ (p r - c).arg ≤ (p j - c).arg
      else (p i - c).arg ≤ (p r - c).arg ∨ (p r - c).arg ≤ (p j - c).arg := by
    change (if _ then _ else _) at hcircle
    rw [← hr] at hcircle
    exact hcircle
  have hend := next_circular_interval_endpoints
    (by have := three_le_affineVertices f hcompact c hc; omega)
    (fun r => (p r - c).arg) (orderedAffineVertex_arg_strictMono f c hc) i r hbetween
  have hcoord : v = s • (1 : ℂ) + t • u := coordinate_decomposition u v hu.ne'
  have hre : v.re = s + t * u.re := by
    simpa only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
      using congrArg Complex.re hcoord
  have him : v.im = t * u.im := by
    simpa only [Complex.add_im, Complex.smul_im, Complex.one_im, smul_eq_mul, mul_zero, zero_add]
      using congrArg Complex.im hcoord
  rcases hend with hend | hend
  · have hxEq : x = p i := by rw [← hr, hend]
    have hv : v = 1 := by dsimp only [v]; rw [hxEq, div_self ha0]
    rw [hv, Complex.one_im] at him
    exact (mul_pos hst.2 hu).ne' him.symm
  · have hxEq : x = p j := by rw [← hr, hend]
    have hv : v = u := by dsimp only [v, u]; rw [hxEq]
    rw [hv] at hre him
    have htone : t = 1 := by nlinarith
    rw [htone, one_mul] at hre
    linarith [hst.1]


include hcompact in
lemma orderedAffineVertex_edge_nonpos_region (i : Fin (affineVertices f).card) (x : ℂ)
    (hx : x ∈ affineRegion f) :
    neighbourEdgeAffine c (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) x ≤ 0 := by
  let E := neighbourEdgeAffine (c) (orderedAffineVertex f c hc i)
    (orderedAffineVertex f c hc (finRotate (affineVertices f).card i))
  have hsub : (affineVertices f : Set ℂ) ⊆ {z | E z ≤ 0} :=
    fun z hz => orderedAffineVertex_edge_nonpos f hcompact c hc i z hz
  have hconv : Convex ℝ {z | E z ≤ 0} := Convex.affine_preimage E.toAffineMap (convex_Iic 0)
  have hh := convexHull_min hsub hconv
  rw [convexHull_affineVertices f hcompact] at hh
  exact hh hx


include hcompact in
lemma orderedAffineVertex_edge_strict (i j : Fin (affineVertices f).card)
    (hji : j ≠ i) (hjn : j ≠ finRotate (affineVertices f).card i) :
    neighbourEdgeAffine c (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i))
        (orderedAffineVertex f c hc j) < 0 := by
  let p := orderedAffineVertex f c hc
  let n := (affineVertices f).card
  let E := neighbourEdgeAffine (c) (p i) (p (finRotate n i))
  have hnorm := orderedAffineVertex_ne_center f c hc i
  have hgap := orderedAffineVertex_gap_im_pos f hcompact c hc i
  have hlin : E.contLinear ≠ 0 := neighbourEdgeAffine_linear_ne_zero _ _ _ hnorm hgap
  have hle : ∀ z ∈ affineRegion f, E z ≤ 0 :=
    orderedAffineVertex_edge_nonpos_region f hcompact c hc i
  have hi := orderedAffineVertex_extreme f c hc i
  have hn := orderedAffineVertex_extreme f c hc (finRotate n i)
  have hj := orderedAffineVertex_extreme f c hc j
  apply lt_of_le_of_ne (hle _ hj.1)
  intro he
  let fs : Fin 1 → ℂ →ᴬ[ℝ] ℝ := fun _ => E
  have hsub : affineRegion f ⊆ affineRegion fs := by
    intro z hz k
    exact hle z hz
  have hcontactCol := collinear_affineContact fs 0 hlin
  have hcol : Collinear ℝ ({p i, p (finRotate n i), p j} : Set ℂ) := hcontactCol.subset (by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hsub hi.1, neighbourEdgeAffine_left _ _ _ hnorm⟩
    · exact ⟨hsub hn.1, neighbourEdgeAffine_right _ _ _⟩
    · exact ⟨hsub hj.1, he⟩)
  have hinj := orderedAffineVertex_injective f c hc
  exact no_three_collinear_extremes _ hi hn hj
    (orderedAffineVertex_adjacent_ne f hcompact c hc i)
    (hinj.ne hji.symm) (hinj.ne hjn.symm) hcol


include hcompact in
/-- The entire actual extreme set admits the genuine strict supporting cyclic order.
No cyclic order or desired supporting edge is assumed. -/
theorem orderedAffineVertex_strictConvexCycle : StrictConvexCycle (orderedAffineVertex f c hc) := by
  intro i j hji hjn
  have hn := orderedAffineVertex_edge_strict f hcompact c hc i j hji hjn
  have he := neighbourEdgeAffine_orientation (c)
    (orderedAffineVertex f c hc i)
    (orderedAffineVertex f c hc (finRotate (affineVertices f).card i))
    (orderedAffineVertex f c hc j) (orderedAffineVertex_ne_center f c hc i)
  have hp := mul_neg_of_pos_of_neg
    (Complex.normSq_pos.mpr (orderedAffineVertex_ne_center f c hc i)) hn
  linarith




include hcompact in
lemma orderedAffineVertex_center_left (i : Fin (affineVertices f).card) :
    0 < orient (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) c := by
  have he := neighbourEdgeAffine_orientation c (orderedAffineVertex f c hc i)
    (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) c
    (orderedAffineVertex_ne_center f c hc i)
  rw [neighbourEdgeAffine_center] at he
  have hp := mul_pos (Complex.normSq_pos.mpr (orderedAffineVertex_ne_center f c hc i))
    (orderedAffineVertex_gap_im_pos f hcompact c hc i)
  nlinarith

end Affine

section Faces
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))
include hcompact hc

/-- Every original cyclic chord is one entire genuine nondegenerate true face. -/
lemma cyclicChord_trueFace_exists (i : Fin (affineVertices f).card) :
    ∃ e : TrueFace f, e.val = segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
  let a := orderedAffineVertex f c hc i
  let b := orderedAffineVertex f c hc (finRotate (affineVertices f).card i)
  let m := midpoint ℝ a b
  let E := neighbourEdgeAffine c a b
  have ha := orderedAffineVertex_extreme f c hc i
  have hb := orderedAffineVertex_extreme f c hc (finRotate (affineVertices f).card i)
  have hab : a ≠ b := orderedAffineVertex_adjacent_ne f hcompact c hc i
  have hm : m ∈ openSegment ℝ a b := midpoint_mem_openSegment a b
  have hmS : m ∈ affineRegion f := (convex_affineRegion f).segment_subset ha.1 hb.1
    (openSegment_subset_segment ℝ _ _ hm)
  have hm0 : E m = 0 := by
    change E (midpoint ℝ a b) = 0
    change E.toAffineMap (midpoint ℝ a b) = 0
    rw [E.toAffineMap.map_midpoint]
    change midpoint ℝ (E a) (E b) = 0
    rw [show E a = 0 from neighbourEdgeAffine_left c a b
      (orderedAffineVertex_ne_center f c hc i),
      show E b = 0 from neighbourEdgeAffine_right c a b]
    simp
  have hmF := supporting_zero_mem_frontier (affineRegion f) E
    (neighbourEdgeAffine_linear_ne_zero c a b (orderedAffineVertex_ne_center f c hc i)
      (orderedAffineVertex_gap_im_pos f hcompact c hc i))
    (orderedAffineVertex_edge_nonpos_region f hcompact c hc i) hmS hm0
  rw [true_faces_frontier_cover f hcompact] at hmF
  have hmN : m ∉ (affineRegion f).extremePoints ℝ :=
    fun he => (openSegment_disjoint_extremes _ ha.1 hb.1 hab).le_bot ⟨hm, he⟩
  obtain ⟨e, hme⟩ := mem_iUnion.mp (hmF.resolve_left hmN)
  have hae := (face_isExtreme f e).left_mem_of_mem_openSegment ha.1 hb.1
    (faceOpen_subset f hcompact e hme) hm
  have hbe := (face_isExtreme f e).right_mem_of_mem_openSegment ha.1 hb.1
    (faceOpen_subset f hcompact e hme) hm
  have hend := face_endpoints_spec f hcompact e
  have hA := (mem_extremePoints_iff_forall_segment.mp ha).2 _ hend.2.1.1 _ hend.2.2.1.1
    (hend.2.2.2 ▸ hae)
  have hB := (mem_extremePoints_iff_forall_segment.mp hb).2 _ hend.2.1.1 _ hend.2.2.1.1
    (hend.2.2.2 ▸ hbe)
  refine ⟨e, ?_⟩
  rw [hend.2.2.2]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact False.elim (hab (hA.symm.trans hB))
  · rw [hA, hB]
  · rw [hA, hB, segment_symm]
  · exact False.elim (hab (hA.symm.trans hB))

/-- Conversely every true face occurs as one original consecutive chord, including closing. -/
lemma trueFace_cyclicChord_exists (e : TrueFace f) :
    ∃ i : Fin (affineVertices f).card, e.val = segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
  have rep := trueFaceRep_spec f e
  have ends := face_endpoints_spec f hcompact e
  have ha : faceStart f hcompact e ∈ affineContact f (trueFaceRep f e) := by
    rw [rep.2.2, ends.2.2.2]; exact left_mem_segment ℝ _ _
  have hb : faceFinish f hcompact e ∈ affineContact f (trueFaceRep f e) := by
    rw [rep.2.2, ends.2.2.2]; exact right_mem_segment ℝ _ _
  obtain ⟨u, v, hor, _, hsector⟩ := supporting_circular_extremes_eq_pair f _ rep.1 c hc
    ha hb ends.2.1 ends.2.2.1 ends.1
  have hu : u ∈ (affineVertices f : Set ℂ) := by
    rw [coe_affineVertices]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ends.2.1
    · exact ends.2.2.1
  have hv : v ∈ (affineVertices f : Set ℂ) := by
    rw [coe_affineVertices]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ends.2.2.1
    · exact ends.2.1
  obtain ⟨i, hi⟩ := (orderedAffineVertex_range f c hc ▸ hu : u ∈ range _)
  obtain ⟨j, hj⟩ := (orderedAffineVertex_range f c hc ▸ hv : v ∈ range _)
  have huv : u ≠ v := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ends.1
    · exact ends.1.symm
  have hij : i ≠ j := fun hh => huv (hi.symm.trans ((congrArg _ hh).trans hj))
  have hnext : finRotate (affineVertices f).card i = j := by
    apply circular_gap_implies_next (by have := three_le_affineVertices f hcompact c hc; omega)
      (fun r => (orderedAffineVertex f c hc r - c).arg)
      (orderedAffineVertex_arg_strictMono f c hc) i j hij
    intro r hr
    have he : orderedAffineVertex f c hc r ∈ ({u, v} : Set ℂ) := by
      rw [← hsector]
      refine ⟨orderedAffineVertex_extreme f c hc r, ?_⟩
      change (if (u - c).arg ≤ (v - c).arg then _ else _)
      rwa [← hi, ← hj]
    rcases he with he | he
    · exact Or.inl (orderedAffineVertex_injective f c hc (he.trans hi.symm))
    · exact Or.inr (orderedAffineVertex_injective f c hc (he.trans hj.symm))
  have he : e.val = segment ℝ u v := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ends.2.2.2
    · exact ends.2.2.2.trans (segment_symm ℝ _ _)
  refine ⟨i, ?_⟩
  rw [he, ← hi, ← hj, hnext]

/-- The actual cyclic edge index, as a member of the original true face directory. -/
def cyclicTrueFace (i : Fin (affineVertices f).card) : TrueFace f :=
  (cyclicChord_trueFace_exists f hcompact c hc i).choose

lemma cyclicTrueFace_spec (i : Fin (affineVertices f).card) :
    (cyclicTrueFace f hcompact c hc i).val = segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) :=
  (cyclicChord_trueFace_exists f hcompact c hc i).choose_spec

lemma cyclicTrueFace_injective : Function.Injective (cyclicTrueFace f hcompact c hc) := by
  intro i j he
  have hs := congrArg Subtype.val he
  rw [cyclicTrueFace_spec, cyclicTrueFace_spec] at hs
  have hi := orderedAffineVertex_extreme f c hc i
  have hni := orderedAffineVertex_extreme f c hc (finRotate (affineVertices f).card i)
  have hj := orderedAffineVertex_extreme f c hc j
  have hnj := orderedAffineVertex_extreme f c hc (finRotate (affineVertices f).card j)
  have ha : orderedAffineVertex f c hc j ∈ segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
    rw [hs]; exact left_mem_segment ℝ _ _
  have hb : orderedAffineVertex f c hc (finRotate (affineVertices f).card j) ∈
      segment ℝ (orderedAffineVertex f c hc i)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
    rw [hs]; exact right_mem_segment ℝ _ _
  rcases (mem_extremePoints_iff_forall_segment.mp hj).2 _ hi.1 _ hni.1 ha with h | h
  · exact orderedAffineVertex_injective f c hc h
  rcases (mem_extremePoints_iff_forall_segment.mp hnj).2 _ hi.1 _ hni.1 hb with h' | h'
  · have hleft := orderedAffineVertex_center_left f hcompact c hc i
    have hright := orderedAffineVertex_center_left f hcompact c hc j
    rw [← h, ← h', orient_reverse] at hright
    linarith
  · exact (finRotate (affineVertices f).card).injective
      (orderedAffineVertex_injective f c hc h')

lemma cyclicTrueFace_surjective : Function.Surjective (cyclicTrueFace f hcompact c hc) := by
  intro e
  obtain ⟨i, hi⟩ := trueFace_cyclicChord_exists f hcompact c hc e
  exact ⟨i, Subtype.ext ((cyclicTrueFace_spec f hcompact c hc i).trans hi.symm)⟩

/-- A TRUE edge-by-edge bijection, not an assumed cyclic model or redundant support count. -/
def cyclicTrueFaceEquiv : Fin (affineVertices f).card ≃ TrueFace f :=
  Equiv.ofBijective (cyclicTrueFace f hcompact c hc)
    ⟨cyclicTrueFace_injective f hcompact c hc, cyclicTrueFace_surjective f hcompact c hc⟩

end Faces
end WP.Geometry.HyperbolicModel.ConvexDomain
