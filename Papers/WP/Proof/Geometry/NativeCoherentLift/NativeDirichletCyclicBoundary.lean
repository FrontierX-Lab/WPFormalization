import Mathlib.GroupTheory.Perm.Cycle.Factors
import Papers.WP.Proof.Geometry.CompactConvexOrderedPolygon
import Papers.WP.Proof.Geometry.FinitePermutationQuotients
import Papers.WP.Proof.Geometry.KleinBisectorRigidity
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletContactTranspose
import Papers.WP.Proof.Geometry.NativeCoherentLift.PairedPolygonSigns
import Papers.WP.Proof.Geometry.RelativeSeamEndpointOrientation

/-! Genuine nondegenerate native projective contacts retain their unique
original comparison label, without choosing a lift of any deck matrix. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

private theorem affine_zero_pair_transverse (f : ℂ →ᴬ[ℝ] ℝ) (c x y : ℂ)
    (hxy : x ≠ y) (hfx : f x = 0) (hfy : f y = 0) (hfc : f c ≠ 0) :
    x - c ≠ 0 ∧ ((y - c) / (x - c)).im ≠ 0 := by
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr fun h => hfc (h ▸ hfx)
  refine ⟨hxc, ?_⟩
  intro hz
  let u := (y - c) / (x - c)
  have hu : (u.re : ℂ) = u := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hz.symm)
  have hcoord : y - c = u.re • (x - c) := by
    rw [Complex.real_smul, hu]
    exact (div_mul_cancel₀ _ hxc).symm
  have hv := congrArg f.contLinear hcoord
  have hLinear (w : ℂ) : f.contLinear (w - c) = f w - f c := f.contLinear_map_vsub w c
  rw [map_smul, hLinear y, hLinear x, hfx, hfy] at hv
  have hs : u.re = 1 := by
    change 0 - f c = u.re * (0 - f c) at hv
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.re - 1) * f c = 0 by linarith)).resolve_right hfc
  rw [hs, one_smul] at hcoord
  exact hxy (sub_left_inj.mp hcoord).symm

/-- A positive-length Dirichlet contact has just one original deck label.
The input consists of two distinct genuine points, so no finite-list or
cyclic-enumeration hypothesis enters the statement. -/
theorem nativeDirichlet_contact_label_unique (Γ : Subgroup PSL2)
    [DiscreteTopology Γ] (hTF : TorsionFree Γ) (a b : Γ) (ha : a ≠ 1) (hb : b ≠ 1)
    (x y : ℍ) (hxy : x ≠ y)
    (hxa : x ∈ nativeDirichletContact a) (hya : y ∈ nativeDirichletContact a)
    (hxb : x ∈ nativeDirichletContact b) (hyb : y ∈ nativeDirichletContact b) : a = b := by
  let o := UpperHalfPlane.I
  let f := kleinComparisonAffine o (a • o)
  let g := kleinComparisonAffine o (b • o)
  have hfree (d : Γ) (hd : d • o = o) : d = 1 := by
    apply WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ _ d o hd
    intro q hq
    obtain ⟨n, hn, hqn⟩ := hq.exists_pow_eq_one
    exact hTF q n hn hqn
  have hao : a • o ≠ o := fun h => ha (hfree a h)
  have hbo : b • o ≠ o := fun h => hb (hfree b h)
  have hcenter (d : Γ) (hd : d • o ≠ o) : kleinComparisonAffine o (d • o) (klein o) ≠ 0 := by
    intro h
    have he := (dist_eq_iff_kleinDistanceForm_zero o (d • o) o).mpr h
    exact hd (dist_eq_zero.mp (he.symm.trans (dist_self o))).symm
  have hfx : f (klein x) = 0 := (dist_eq_iff_kleinDistanceForm_zero o (a • o) x).mp hxa.2
  have hfy : f (klein y) = 0 := (dist_eq_iff_kleinDistanceForm_zero o (a • o) y).mp hya.2
  have hgx : g (klein x) = 0 := (dist_eq_iff_kleinDistanceForm_zero o (b • o) x).mp hxb.2
  have hgy : g (klein y) = 0 := (dist_eq_iff_kleinDistanceForm_zero o (b • o) y).mp hyb.2
  have hkl (h : klein x = klein y) : x = y := kleinHomeomorph.injective (Subtype.ext h)
  obtain ⟨hn, ht⟩ := affine_zero_pair_transverse f (klein o) (klein x) (klein y)
    (fun h => hxy (hkl h)) hfx hfy (hcenter a hao)
  obtain ⟨t, ht0, he⟩ := affine_zero_pair_proportional f g (klein o) (klein x) (klein y)
    hn ht hfx hfy hgx hgy (hcenter a hao) (hcenter b hbo)
  have hsites := kleinDistanceForm_site_rigidity o (a • o) (b • o) t ht0 hao he
  have h : (b⁻¹ * a) • o = o := by
    rw [mul_smul, hsites, inv_smul_smul]
  have hCancel : b⁻¹ * a = b⁻¹ * b := (hfree (b⁻¹ * a) h).trans (inv_mul_cancel b).symm
  exact mul_left_cancel hCancel

#print axioms nativeDirichlet_contact_label_unique

end WP.V5.Stage1.CoherentLift

/-! The entire compact native projective polygon carries actual paired
faces with their original deck labels and no prior choice of SL lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.CyclicBoundary
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

abbrev nativeComparisonFamily {Γ : Subgroup PSL2} (F : Finset Γ) (a : F) : ℂ →ᴬ[ℝ] ℝ :=
  kleinComparisonAffine UpperHalfPlane.I (a.val • UpperHalfPlane.I)

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ]

private theorem nativeComparison_center_nonzero (hTF : TorsionFree Γ) {a : Γ} (ha : a ≠ 1) :
    kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I) (klein UpperHalfPlane.I) ≠ 0 := by
  intro h
  let o := UpperHalfPlane.I
  have hd := (dist_eq_iff_kleinDistanceForm_zero o (a • o) o).mpr h
  apply ha
  apply WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ _ a o
    ((dist_eq_zero.mp (hd.symm.trans (dist_self o))).symm)
  intro b hb
  obtain ⟨n, hn, hbn⟩ := hb.exists_pow_eq_one
  exact hTF b n hn hbn

omit [DiscreteTopology Γ] in
/-- Both actual descriptions identify the entire compact contact,
including its endpoints in the original half plane. -/
theorem nativeDirichlet_klein_contact (F : Finset Γ)
    (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F)) (a : Γ) :
    klein '' nativeDirichletContact a = {w ∈ affineRegion (nativeComparisonFamily F) |
      kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I) w = 0} := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hModel ▸ mem_image_of_mem klein hx.1,
      (dist_eq_iff_kleinDistanceForm_zero _ _ x).mp hx.2⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨x, hx, rfl⟩ := hModel.symm ▸ hw
    exact ⟨x, ⟨hx, (dist_eq_iff_kleinDistanceForm_zero _ _ x).mpr h0⟩, rfl⟩

omit [DiscreteTopology Γ] in
private theorem nativeDirichlet_ne_one_of_comparison_linear {a : Γ}
    (ha : (kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I)).contLinear ≠ 0) :
    a ≠ 1 := by
  intro h
  apply ha
  rw [h, one_smul, show kleinComparisonAffine UpperHalfPlane.I UpperHalfPlane.I = 0 by
    ext x
    simp [kleinComparisonAffine_apply, kleinDistanceForm]]
  rfl

/-- A nondegenerate contact is already present in every exact finite
comparison family. At the midpoint an active nonconstant comparison
must vanish at both true endpoints, and the original label is unique. -/
theorem nativeDirichlet_contact_mem_defining (hTF : TorsionFree Γ) (F : Finset Γ)
    (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
    (a : Γ) (ha : a ≠ 1) (hn : (nativeDirichletContact a).Nontrivial) : a ∈ F := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  let f := nativeComparisonFamily F
  let g := kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I)
  have hxg : g (klein x) = 0 := (dist_eq_iff_kleinDistanceForm_zero _ _ x).mp hx.2
  have hyg : g (klein y) = 0 := (dist_eq_iff_kleinDistanceForm_zero _ _ y).mp hy.2
  have hxP : klein x ∈ affineRegion f := hModel ▸ mem_image_of_mem klein hx.1
  have hyP : klein y ∈ affineRegion f := hModel ▸ mem_image_of_mem klein hy.1
  let m := midpoint ℝ (klein x) (klein y)
  have hmP : m ∈ affineRegion f := (convex_affineRegion f).midpoint_mem hxP hyP
  have hmg : g m = 0 := by
    change g.toAffineMap (midpoint ℝ (klein x) (klein y)) = _
    rw [g.toAffineMap.map_midpoint]
    change midpoint ℝ (g (klein x)) (g (klein y)) = _
    rw [hxg, hyg, midpoint_self]
  have hLinear : g.contLinear ≠ 0 := by
    intro h0
    have he := g.contLinear_map_vsub (klein UpperHalfPlane.I) (klein x)
    rw [h0, hxg] at he
    have hz : g (klein UpperHalfPlane.I) = 0 := by
      change 0 = g (klein UpperHalfPlane.I) - 0 at he
      linarith
    exact nativeComparison_center_nonzero hTF ha hz
  have hSide : ∀ w ∈ affineRegion f, g w ≤ 0 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hModel.symm ▸ hw
    exact (dist_le_iff_klein_halfplane _ _ z).mp (hz a)
  have hmFront := supporting_zero_mem_frontier _ g hLinear hSide hmP hmg
  obtain ⟨b, hbLin, hb⟩ := exists_nonconstant_contact_at_frontier f hmFront
  have hmOpen : m ∈ openSegment ℝ (klein x) (klein y) :=
    midpoint_mem_openSegment _ _
  have hxa := (isExtreme_affineContact f b).left_mem_of_mem_openSegment hxP hyP hb hmOpen
  have hya := (isExtreme_affineContact f b).right_mem_of_mem_openSegment hxP hyP hb hmOpen
  have hxb : x ∈ nativeDirichletContact b.val :=
    ⟨hx.1, (dist_eq_iff_kleinDistanceForm_zero _ _ x).mpr hxa.2⟩
  have hyb : y ∈ nativeDirichletContact b.val :=
    ⟨hy.1, (dist_eq_iff_kleinDistanceForm_zero _ _ y).mpr hya.2⟩
  have he := nativeDirichlet_contact_label_unique Γ hTF a b.val ha
    (nativeDirichlet_ne_one_of_comparison_linear hbLin) x y hxy hx hy hxb hyb
  exact he.symm ▸ b.property

/-- The actual deck label attached to a genuine side. -/
def nativeDirichlet_faceLabel (F : Finset Γ) (e : TrueFace (nativeComparisonFamily F)) : Γ :=
  (trueFaceRep (nativeComparisonFamily F) e).val

theorem nativeDirichlet_faceLabel_ne_one (F : Finset Γ) (e : TrueFace (nativeComparisonFamily F)) :
    nativeDirichlet_faceLabel F e ≠ 1 :=
  nativeDirichlet_ne_one_of_comparison_linear (trueFaceRep_spec (nativeComparisonFamily F) e).1

theorem nativeDirichlet_faceLabel_image (F : Finset Γ)
    (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
    (e : TrueFace (nativeComparisonFamily F)) :
    klein '' nativeDirichletContact (nativeDirichlet_faceLabel F e) = e.val :=
  (nativeDirichlet_klein_contact F hModel _).trans
    (trueFaceRep_spec (nativeComparisonFamily F) e).2.2

#print axioms nativeDirichlet_contact_mem_defining
#print axioms nativeDirichlet_faceLabel_image

end WP.V5.Stage1.CoherentLift

/-! Genuine projective deck inversion permutes the complete set of true
compact Dirichlet faces and has no fixed face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ]
variable (hTF : TorsionFree Γ) (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))

omit [DiscreteTopology Γ] in
private theorem contact_nontrivial_of_klein_image_nontrivial {a : Γ}
    (h : (klein '' nativeDirichletContact a).Nontrivial) : (nativeDirichletContact a).Nontrivial := by
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := h
  exact ⟨x, hx, y, hy, fun h => hxy (congrArg klein h)⟩

omit [DiscreteTopology Γ] in
private theorem contact_klein_image_nontrivial {a : Γ}
    (h : (nativeDirichletContact a).Nontrivial) : (klein '' nativeDirichletContact a).Nontrivial := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨klein x, mem_image_of_mem _ hx, klein y, mem_image_of_mem _ hy,
    fun h => hxy (kleinHomeomorph.injective (Subtype.ext h))⟩

omit [DiscreteTopology Γ] in
private theorem nontrivial_contact_inverse {a : Γ}
    (h : (nativeDirichletContact a).Nontrivial) : (nativeDirichletContact a⁻¹).Nontrivial := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  let e := nativeDirichletContactEquiv a
  let x' := e ⟨x, hx⟩
  let y' := e ⟨y, hy⟩
  exact ⟨x'.val, x'.property, y'.val, y'.property,
    fun h => hxy (congrArg Subtype.val (e.injective (Subtype.ext h)))⟩

include hTF in
private theorem nativeDirichlet_nonconstant_contact {a : Γ}
    (ha : a ≠ 1) (x : ℍ) (hx : x ∈ nativeDirichletContact a) :
    (kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I)).contLinear ≠ 0 := by
  let o := UpperHalfPlane.I
  let f := kleinComparisonAffine o (a • o)
  have hx0 : f (klein x) = 0 := (dist_eq_iff_kleinDistanceForm_zero _ _ x).mp hx.2
  intro h
  have he := f.contLinear_map_vsub (klein o) (klein x)
  change f.contLinear = 0 at h
  rw [h, hx0] at he
  have hz : f (klein o) = 0 := by
    change 0 = f (klein o) - 0 at he
    linarith
  have hd := (dist_eq_iff_kleinDistanceForm_zero o (a • o) o).mpr hz
  apply ha
  apply WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ _ a o
    (dist_eq_zero.mp (hd.symm.trans (dist_self o))).symm
  intro b hb
  obtain ⟨n, hn, hn'⟩ := hb.exists_pow_eq_one
  exact hTF b n hn hn'

include hTF hModel in
private theorem nativeDirichletContact_mem_faces {a : Γ} (ha : a ≠ 1)
    (hn : (nativeDirichletContact a).Nontrivial) :
    klein '' nativeDirichletContact a ∈ trueFaceSets (nativeComparisonFamily F) := by
  classical
  let j : F := ⟨a, nativeDirichlet_contact_mem_defining hTF F hModel a ha hn⟩
  have he : klein '' nativeDirichletContact a = affineContact (nativeComparisonFamily F) j :=
    nativeDirichlet_klein_contact F hModel a
  have hne := contact_klein_image_nontrivial hn
  have hLine := nativeDirichlet_nonconstant_contact hTF ha _ hn.nonempty.choose_spec
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLine, he ▸ hne⟩, he.symm⟩

include hTF hModel in
/-- Whole actual opposite face, carrying the inverse projective label. -/
def nativeDirichletFaceOpposite (e : TrueFace (nativeComparisonFamily F)) :
    TrueFace (nativeComparisonFamily F) := by
  let a := nativeDirichlet_faceLabel F e
  have hane := nativeDirichlet_faceLabel_ne_one F e
  have hImage : klein '' nativeDirichletContact a = e.val := nativeDirichlet_faceLabel_image F hModel e
  have ht : e.val.Nontrivial :=
    (trueFaceRep_spec (nativeComparisonFamily F) e).2.2 ▸ (trueFaceRep_spec (nativeComparisonFamily F) e).2.1
  have hc := nontrivial_contact_inverse (contact_nontrivial_of_klein_image_nontrivial (hImage.symm ▸ ht))
  exact ⟨klein '' nativeDirichletContact a⁻¹,
    nativeDirichletContact_mem_faces hTF F hModel (inv_ne_one.mpr hane) hc⟩

include hTF in
private theorem nativeDirichlet_label_unique_of_contact_images (a b : Γ) (ha : a ≠ 1) (hb : b ≠ 1)
    (hn : (nativeDirichletContact a).Nontrivial)
    (he : klein '' nativeDirichletContact a = klein '' nativeDirichletContact b) : a = b := by
  have hEq : nativeDirichletContact a = nativeDirichletContact b :=
    (Set.image_injective.mpr (fun _ _ h => kleinHomeomorph.injective (Subtype.ext h))) he
  obtain ⟨x, hx, y, hy, hxy⟩ := hn
  exact nativeDirichlet_contact_label_unique Γ hTF a b ha hb x y hxy hx hy (hEq ▸ hx) (hEq ▸ hy)

theorem nativeDirichletFaceOpposite_label (e : TrueFace (nativeComparisonFamily F)) :
    nativeDirichlet_faceLabel F (nativeDirichletFaceOpposite hTF F hModel e) =
      (nativeDirichlet_faceLabel F e)⁻¹ := by
  let e' := nativeDirichletFaceOpposite hTF F hModel e
  let a := nativeDirichlet_faceLabel F e'
  have he : klein '' nativeDirichletContact a = e'.val := nativeDirichlet_faceLabel_image F hModel e'
  have ht : e'.val.Nontrivial :=
    (trueFaceRep_spec (nativeComparisonFamily F) e').2.2 ▸ (trueFaceRep_spec (nativeComparisonFamily F) e').2.1
  exact nativeDirichlet_label_unique_of_contact_images hTF a _
    (nativeDirichlet_faceLabel_ne_one F e') (inv_ne_one.mpr (nativeDirichlet_faceLabel_ne_one F e))
    (contact_nontrivial_of_klein_image_nontrivial (he.symm ▸ ht)) he

theorem nativeDirichletFaceOpposite_involutive : Function.Involutive (nativeDirichletFaceOpposite hTF F hModel) := by
  intro e
  apply Subtype.ext
  change klein '' nativeDirichletContact (nativeDirichlet_faceLabel F
      (nativeDirichletFaceOpposite hTF F hModel e))⁻¹ = e.val
  rw [nativeDirichletFaceOpposite_label, inv_inv]
  exact nativeDirichlet_faceLabel_image F hModel e

theorem nativeDirichletFaceOpposite_ne (e : TrueFace (nativeComparisonFamily F)) :
    nativeDirichletFaceOpposite hTF F hModel e ≠ e := by
  intro h
  let a := nativeDirichlet_faceLabel F e
  have hInv : a = a⁻¹ := (congrArg (nativeDirichlet_faceLabel F) h).symm.trans
    (nativeDirichletFaceOpposite_label hTF F hModel e)
  have hSq : a ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hInv
  exact (nativeDirichlet_faceLabel_ne_one F e) (hTF a 2 (by decide) hSq)

#print axioms nativeDirichletFaceOpposite_involutive
#print axioms nativeDirichletFaceOpposite_ne

end WP.V5.Stage1.CoherentLift

/-! The actual compact projective side-pairing reverses the original
cyclic vertex order. Each isolated comparison may use an arbitrary
linear representative, whose own cyclic subgroup acts freely. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)

include hTF in
private theorem native_projective_action_free : IsCancelSMul Γ ℍ := by
  apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ
  intro a ha
  obtain ⟨n, hn, he⟩ := ha.exists_pow_eq_one
  exact hTF a n hn he

include hTF in
private theorem native_cyclic_representative_free (a : Γ) (ha : a ≠ 1)
    (A : SL(2, ℝ)) (hA : (QuotientGroup.mk A : PSL2) = (a : PSL2)) :
    IsCancelSMul (Subgroup.zpowers A) ℍ := by
  let := native_projective_action_free (Γ := Γ) hTF
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro B z hz
  obtain ⟨n, hn⟩ := B.property
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have he : q (B : SL(2, ℝ)) = (a ^ n : Γ).val := by
    rw [← hn, map_zpow, Subgroup.coe_zpow]
    exact congrArg (fun x : PSL2 => x ^ n) hA
  have hfix : (a ^ n) • z = z := by
    change ((a ^ n : Γ) : PSL2) • z = z
    rw [← he, show q (B : SL(2, ℝ)) = (QuotientGroup.mk (B : SL(2, ℝ)) : PSL2) from rfl, mk_smul]
    exact hz
  have hfinite : ¬ IsOfFinOrder a := by
    intro hc
    obtain ⟨m, hm, he'⟩ := hc.exists_pow_eq_one
    exact ha (hTF a m hm he')
  have hn0 : n = 0 := (injective_zpow_iff_not_isOfFinOrder.mpr hfinite)
    ((IsCancelSMul.eq_one_of_smul hfix).trans (zpow_zero a).symm)
  apply Subtype.ext
  change (B : SL(2, ℝ)) = 1
  simpa only [hn0, zpow_zero] using hn.symm

variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "P" => orderedAffineVertex (nativeComparisonFamily F) (klein UpperHalfPlane.I) hCenter
local notation "faces" => cyclicTrueFaceEquiv (nativeComparisonFamily F) hCompact (klein UpperHalfPlane.I) hCenter
local notation "next" => finRotate N

omit [DiscreteTopology Γ] in
include hModel in
private theorem exists_nativeDirichletVertex_point (i : Fin N) :
    ∃ z : ℍ, z ∈ nativeClosedDirichlet Γ ∧ klein z = P i := by
  change P i ∈ klein '' nativeClosedDirichlet Γ
  rw [hModel]
  exact (orderedAffineVertex_extreme _ _ hCenter i).1

/-- Every ordered vertex of the true compact polygon is an original
finite point of the same upper-half-plane cell. -/
def nativeDirichletVertex (i : Fin N) : ℍ :=
  (exists_nativeDirichletVertex_point F hModel hCenter i).choose

omit [DiscreteTopology Γ] in
theorem nativeDirichletVertex_spec (i : Fin N) :
    nativeDirichletVertex F hModel hCenter i ∈ nativeClosedDirichlet Γ ∧
      klein (nativeDirichletVertex F hModel hCenter i) = P i :=
  (exists_nativeDirichletVertex_point F hModel hCenter i).choose_spec

/-- The complete true cyclic side involution, with its inverse specified
by the actual opposite face. -/
def nativeDirichletCyclicPairing : Equiv.Perm (Fin N) :=
  (faces).trans (({
    toFun := nativeDirichletFaceOpposite hTF F hModel
    invFun := nativeDirichletFaceOpposite hTF F hModel
    left_inv := nativeDirichletFaceOpposite_involutive hTF F hModel
    right_inv := nativeDirichletFaceOpposite_involutive hTF F hModel } : Equiv.Perm _).trans ((faces).symm))

def nativeDirichletCyclicLabel (i : Fin N) : Γ := nativeDirichlet_faceLabel F (faces i)

include hTF in
theorem nativeDirichletCyclicPairing_ne (i : Fin N) :
    nativeDirichletCyclicPairing hTF F hModel hCompact hCenter i ≠ i := by
  intro h
  apply nativeDirichletFaceOpposite_ne hTF F hModel (faces i)
  simpa only [nativeDirichletCyclicPairing, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.coe_fn_mk] using congrArg faces h

theorem nativeDirichletCyclicLabel_opposite (i : Fin N) :
    nativeDirichletCyclicLabel F hCompact hCenter
      (nativeDirichletCyclicPairing hTF F hModel hCompact hCenter i) =
      (nativeDirichletCyclicLabel F hCompact hCenter i)⁻¹ := by
  simpa only [nativeDirichletCyclicLabel, nativeDirichletCyclicPairing, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.coe_fn_mk] using nativeDirichletFaceOpposite_label hTF F hModel (faces i)

/-- Each actual projective side transform reverses the two true consecutive
vertices of the opposite side. -/
theorem nativeDirichletCyclic_endpoints_reverse (i : Fin N) :
    let j := nativeDirichletCyclicPairing hTF F hModel hCompact hCenter i
    let a := nativeDirichletCyclicLabel F hCompact hCenter i
    let v := nativeDirichletVertex F hModel hCenter
    a⁻¹ • v i = v (next j) ∧ a⁻¹ • v (next i) = v j := by
  let j := nativeDirichletCyclicPairing hTF F hModel hCompact hCenter i
  let a := nativeDirichletCyclicLabel F hCompact hCenter i
  let v := nativeDirichletVertex F hModel hCenter
  let o := UpperHalfPlane.I
  have ha : a ≠ 1 := nativeDirichlet_faceLabel_ne_one F (faces i)
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (a : PSL2)
  let H := Subgroup.zpowers A
  let : IsCancelSMul H ℍ := native_cyclic_representative_free hTF a ha A hA
  let γ : H := ⟨A, Subgroup.mem_zpowers A⟩
  have hγ : γ ≠ 1 := by
    intro hh
    apply ha
    apply Subtype.ext
    have hAA : A = 1 := congrArg Subtype.val hh
    rw [← hA, hAA]
    rfl
  have hAct (z : ℍ) : γ • z = a • z := by
    change A • z = (a : PSL2) • z
    rw [← hA, mk_smul]
  have hInv (z : ℍ) : γ⁻¹ • z = a⁻¹ • z := by
    change A⁻¹ • z = ((a : PSL2)⁻¹) • z
    let q := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
    have he : q A⁻¹ = ((a : PSL2)⁻¹) := by rw [map_inv]; exact congrArg Inv.inv hA
    rw [← he]
    exact (mk_smul A⁻¹ z).symm
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹
  have hg (x : ℍ) : kleinAction g (klein x) = klein (a⁻¹ • x) := by
    rw [kleinAction_klein]
    exact congrArg klein (hInv x)
  have hcontact (k : Fin N) :
      klein '' nativeDirichletContact (nativeDirichletCyclicLabel F hCompact hCenter k) =
        segment ℝ (P k) (P (next k)) :=
    (nativeDirichlet_faceLabel_image F hModel (faces k)).trans (cyclicTrueFace_spec _ hCompact _ hCenter k)
  have he : klein '' nativeDirichletContact a⁻¹ = segment ℝ (P j) (P (next j)) := by
    rw [← nativeDirichletCyclicLabel_opposite hTF F hModel hCompact hCenter i]
    exact hcontact j
  have hImage : kleinAction g '' segment ℝ (P i) (P (next i)) = segment ℝ (P j) (P (next j)) := by
    rw [← hcontact i, ← he]
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a⁻¹ • x, nativeContact_inv_mapsTo a hx, (hg x).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hx : a • y ∈ nativeDirichletContact a := by
        simpa only [inv_inv] using nativeContact_inv_mapsTo a⁻¹ hy
      refine ⟨klein (a • y), ⟨a • y, hx, rfl⟩, ?_⟩
      rw [hg, inv_smul_smul]
  have hSub : affineRegion (nativeComparisonFamily F) ⊆ closedBall (0 : ℂ) 1 := by
    rw [← hModel]
    rintro _ ⟨x, _, rfl⟩
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (klein_norm_lt_one x).le)
  have h0 (w : ℂ) (hw : w ∈ segment ℝ (P i) (P (next i))) :
      kleinDistanceForm o (γ • o) w = 0 := by
    rw [← hcontact i] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rw [hAct]
    exact (dist_eq_iff_kleinDistanceForm_zero o _ x).mp hx.2
  have hSwap := relative_seam_endpoints_reverse H o (nativeComparisonFamily F) hCompact hCenter hSub
    i j γ hγ (h0 _ (left_mem_segment ℝ _ _)) (h0 _ (right_mem_segment ℝ _ _)) hImage
  have hk (k : Fin N) : klein (v k) = P k := (nativeDirichletVertex_spec F hModel hCenter k).2
  have hs₁ : kleinAction g (P i) = P (next j) := hSwap.1
  have hs₂ : kleinAction g (P (next i)) = P j := hSwap.2
  change a⁻¹ • v i = v (next j) ∧ a⁻¹ • v (next i) = v j
  refine ⟨kleinHomeomorph.injective (Subtype.ext ?_), kleinHomeomorph.injective (Subtype.ext ?_)⟩
  · change klein (a⁻¹ • v i) = klein (v (next j))
    rw [← hg, hk, hs₁, hk]
  · change klein (a⁻¹ • v (next i)) = klein (v j)
    rw [← hg, hk, hs₂, hk]

#print axioms nativeDirichletCyclic_endpoints_reverse

end WP.V5.Stage1.CoherentLift

/-! An actual interior point of an original cyclic side has precisely the
original opposite-side identification in its native quotient fiber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "P" => orderedAffineVertex (nativeComparisonFamily F) (klein UpperHalfPlane.I) hCenter
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "faces" => cyclicTrueFaceEquiv (nativeComparisonFamily F) hCompact (klein UpperHalfPlane.I) hCenter
local notation "next" => finRotate N
local notation "label" => nativeDirichletCyclicLabel F hCompact hCenter

include hModel in
/-- In the native quotient every genuine open cyclic side has just itself
and its actual inverse-side point in each fiber. -/
theorem nativeDirichlet_open_side_fibre (i : Fin N) (x y : nativeClosedDirichlet Γ)
    (hx : klein x.val ∈ openSegment ℝ (P i) (P (next i))) :
    projection (nativeSurfaceGroup Γ hTF) x.val = projection (nativeSurfaceGroup Γ hTF) y.val ↔
      x = y ∨ y.val = (label i)⁻¹ • x.val := by
  let o := UpperHalfPlane.I
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    obtain ⟨a, ha, hmove, _, h0, _⟩ := native_closed_dirichlet_fibre_frontier Γ hTF x y hxy h
    have hA : v i ∈ nativeClosedDirichlet Γ := (nativeDirichletVertex_spec F hModel hCenter i).1
    have hB : v (next i) ∈ nativeClosedDirichlet Γ := (nativeDirichletVertex_spec F hModel hCenter (next i)).1
    have hkA : klein (v i) = P i := (nativeDirichletVertex_spec F hModel hCenter i).2
    have hkB : klein (v (next i)) = P (next i) := (nativeDirichletVertex_spec F hModel hCenter (next i)).2
    have hfA : kleinDistanceForm o (a • o) (P i) ≤ 0 := by
      rw [← hkA]
      exact (dist_le_iff_klein_halfplane o _ _).mp (hA a)
    have hfB : kleinDistanceForm o (a • o) (P (next i)) ≤ 0 := by
      rw [← hkB]
      exact (dist_le_iff_klein_halfplane o _ _).mp (hB a)
    obtain ⟨s, t, hs, ht, hsum, hpoint⟩ := hx
    have hMul : s * kleinDistanceForm o (a • o) (P i) +
        t * kleinDistanceForm o (a • o) (P (next i)) = 0 := by
      rw [← kleinDistanceForm_combo o (a • o) _ _ _ _ hsum, hpoint]
      exact h0
    have hZeroA : kleinDistanceForm o (a • o) (P i) = 0 := by
      by_contra hz
      exact (ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs (lt_of_le_of_ne hfA hz))
        (mul_nonpos_of_nonneg_of_nonpos ht.le hfB))) hMul
    have hZeroB : kleinDistanceForm o (a • o) (P (next i)) = 0 := by
      rw [hZeroA, mul_zero, zero_add] at hMul
      exact (mul_eq_zero.mp hMul).resolve_left ht.ne'
    have hxA : v i ∈ nativeDirichletContact a := ⟨hA,
      (dist_eq_iff_kleinDistanceForm_zero _ _ _).mpr (by rw [hkA]; exact hZeroA)⟩
    have hxB : v (next i) ∈ nativeDirichletContact a := ⟨hB,
      (dist_eq_iff_kleinDistanceForm_zero _ _ _).mpr (by rw [hkB]; exact hZeroB)⟩
    have hSide : klein '' nativeDirichletContact (label i) = segment ℝ (P i) (P (next i)) :=
      (nativeDirichlet_faceLabel_image F hModel (faces i)).trans (cyclicTrueFace_spec _ hCompact _ hCenter i)
    have hK : Function.Injective klein := fun _ _ h => kleinHomeomorph.injective (Subtype.ext h)
    have haSide : v i ∈ nativeDirichletContact (label i) := hK.mem_set_image.mp (by
      rw [hkA, hSide]; exact left_mem_segment ℝ _ _)
    have hbSide : v (next i) ∈ nativeDirichletContact (label i) := hK.mem_set_image.mp (by
      rw [hkB, hSide]; exact right_mem_segment ℝ _ _)
    have hNe : v i ≠ v (next i) := by
      intro he
      exact orderedAffineVertex_adjacent_ne _ hCompact _ hCenter i
        (hkA.symm.trans ((congrArg klein he).trans hkB))
    have haLabel := nativeDirichlet_contact_label_unique Γ hTF a (label i) ha
      (nativeDirichlet_faceLabel_ne_one F (faces i)) (v i) (v (next i)) hNe hxA hxB haSide hbSide
    exact Or.inr (haLabel ▸ hmove)
  · rintro (rfl | h)
    · rfl
    · rw [h]
      exact (projection_smul (nativeSurfaceGroup Γ hTF) (label i)⁻¹ x.val).symm

#print axioms nativeDirichlet_open_side_fibre

end WP.V5.Stage1.CoherentLift

/-! Original vertex relations of the native compact projective polygon.
The word follows the actual paired vertices and evaluates to the genuine
central sign for any linear representatives of the original side maps. -/

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter

/-- The genuine oriented vertex-cycle permutation of the original polygon. -/
def nativeDirichletVertexCycle : Equiv.Perm (Fin N) :=
  finRotate N * nativeDirichletCyclicPairing hTF F hModel hCompact hCenter

local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter

/-- The actual inverse side comparison takes a vertex to its next member in
its true vertex cycle. -/
theorem nativeDirichletVertexCycle_action (i : Fin N) : (a i)⁻¹ • v i = v (ν i) :=
  (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).1

/-- Original projective matrices multiplied on the left in their actual
order of transport of the starting vertex. -/
def nativeDirichletVertexWord (i : Fin N) : ℕ → Γ
  | 0 => 1
  | k + 1 => (a ((ν ^ k) i))⁻¹ * nativeDirichletVertexWord i k

local notation "W" => nativeDirichletVertexWord hTF F hModel hCompact hCenter

theorem nativeDirichletVertexWord_action (i : Fin N) (k : ℕ) : W i k • v i = v ((ν ^ k) i) := by
  induction k with
  | zero => simp [nativeDirichletVertexWord]
  | succ k ih =>
    rw [nativeDirichletVertexWord, mul_smul, ih,
      nativeDirichletVertexCycle_action hTF F hModel hCompact hCenter, pow_succ', Equiv.Perm.mul_apply]

/-- Following the actual vertex once around its finite orbit gives an
identity in the original discrete torsion-free projective deck. -/
theorem nativeDirichletVertexWord_cycle_one (i : Fin N) :
    W i (orderOf ((ν).cycleOf i)) = 1 := by
  classical
  let j := orderOf ((ν).cycleOf i)
  have he : (ν ^ j) i = i := calc
    _ = (((ν).cycleOf i) ^ j) i := (Equiv.Perm.cycleOf_pow_apply_self ν i j).symm
    _ = _ := by rw [pow_orderOf_eq_one]; rfl
  have h := nativeDirichletVertexWord_action hTF F hModel hCompact hCenter i (orderOf ((ν).cycleOf i))
  change W i j • v i = v ((ν ^ j) i) at h
  rw [he] at h
  apply WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ _ _ _ h
  intro b hb
  obtain ⟨n, hn, he'⟩ := hb.exists_pow_eq_one
  exact hTF b n hn he'

theorem nativeDirichletVertexWord_eq_ordered (i : Fin N) (k : ℕ) :
    W i k = vertexOrderedWord ν (fun j => (a j)⁻¹) i k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nativeDirichletVertexWord, vertexOrderedWord_succ, ih]

#print axioms nativeDirichletVertexWord_cycle_one

end WP.V5.Stage1.CoherentLift

/-! Exact inverse linear representatives along actual opposite sides,
and the Euler parity of the original projective polygon pairings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FinitePermutationQuotients

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "faces" => cyclicTrueFaceEquiv (nativeComparisonFamily F) hCompact (klein UpperHalfPlane.I) hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter

theorem nativeDirichletCyclicPairing_involutive : Function.Involutive τ := by
  intro i
  apply (faces).injective
  simpa only [nativeDirichletCyclicPairing, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.coe_fn_mk] using nativeDirichletFaceOpposite_involutive hTF F hModel (faces i)

/-- Arbitrary representatives are selected once on each genuine pair;
their actual opposite side uses exactly the inverse matrix. -/
theorem exists_nativeDirichlet_paired_linear_representatives :
    ∃ L : Fin N → SL(2, ℝ),
      (∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val) ∧
      ∀ i, L (τ i) = (L i)⁻¹ := by
  classical
  let q := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  let A (i : Fin N) : SL(2, ℝ) := (QuotientGroup.mk_surjective (((a i)⁻¹ : Γ).val)).choose
  have hA (i : Fin N) : q (A i) = ((a i)⁻¹ : Γ).val :=
    (QuotientGroup.mk_surjective (((a i)⁻¹ : Γ).val)).choose_spec
  let L (i : Fin N) := if i < τ i then A i else (A (τ i))⁻¹
  have hτ : Function.Involutive τ := nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter
  have hRev (i : Fin N) : a (τ i) = (a i)⁻¹ :=
    nativeDirichletCyclicLabel_opposite hTF F hModel hCompact hCenter i
  have hNe (i : Fin N) : τ i ≠ i := nativeDirichletCyclicPairing_ne hTF F hModel hCompact hCenter i
  refine ⟨L, ?_, ?_⟩
  · intro i
    change q (L i) = _
    by_cases h : i < τ i
    · simpa only [L, ite_eq_left h] using hA i
    · simp only [L, ite_eq_right h, map_inv, hA, hRev, inv_inv, Subgroup.coe_inv]
  · intro i
    by_cases h : i < τ i
    · have h' : ¬ τ i < τ (τ i) := by rw [hτ]; exact h.not_gt
      simp only [L, ite_eq_left h, ite_eq_right h']
      rw [hτ i]
    · have h' : τ i < τ (τ i) := by rw [hτ]; exact lt_of_le_of_ne (le_of_not_gt h) (hNe i)
      simp only [L, ite_eq_right h, ite_eq_left h', inv_inv]

/-- The exact cyclic paired-face count and complete actual vertex-orbit
permutation give the even Euler integer for this polygon. -/
theorem nativeDirichlet_paired_euler_even :
    let ht := nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter
    let m := Nat.card (Quotient (involutionSetoid τ ht))
    Even (m + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (finRotate N * τ)))) := by
  let ht := nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter
  let m := Nat.card (Quotient (involutionSetoid τ ht))
  let s := τ
  have hfree (i : Fin N) : s i ≠ i := nativeDirichletCyclicPairing_ne hTF F hModel hCompact hCenter i
  have hCard : N = 2*m := by
    simpa only [Fintype.card_fin] using (card_eq_two_mul_involution_quotient s ht hfree)
  have hN : 3 ≤ N := three_le_affineVertices (nativeComparisonFamily F) hCompact _ hCenter
  have hm : 0 < m := by omega
  have hPow : s^2=1 := by
    ext i
    change (s (s i)).val = i.val
    exact congrArg Fin.val (ht i)
  have general (n : ℕ) (h : n = 2*m) (s' : Equiv.Perm (Fin n)) (hInv : s'^2 = 1)
      (hNe : ∀ i, s' i ≠ i) :
      Even (m + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (finRotate n * s')))) := by
    subst n
    exact paired_polygon_vertex_edge_parity m hm s' hInv hNe
  exact general N hCard s hPow hfree

#print axioms exists_nativeDirichlet_paired_linear_representatives
#print axioms nativeDirichlet_paired_euler_even

end WP.V5.Stage1.CoherentLift
