import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.CompactConvexPhysicalBoundaryAngles
import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Mathlib.Geometry.Manifold.Instances.Real
import Papers.WP.Proof.Geometry.IdealFrameOrientation

set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology Filter

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicCusps PrimitiveAxisBridge

/-- Restrict a genuine ambient partial chart to corresponding subspaces. The
matching condition is proved from the actual geometric halfplane below. -/
def restrictNativeSubspaces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (A : Set X) (B : Set Y)
    [Nonempty A] [Nonempty B]
    (hmatch : ∀ x ∈ e.source, x ∈ A ↔ e x ∈ B) : OpenPartialHomeomorph A B where
  toFun x := if h : e x.val ∈ B then ⟨e x.val, h⟩ else Classical.arbitrary B
  invFun y := if h : e.symm y.val ∈ A then ⟨e.symm y.val, h⟩ else Classical.arbitrary A
  source := Subtype.val ⁻¹' e.source
  target := Subtype.val ⁻¹' e.target
  map_source' := by
    intro x hx
    have hm := (hmatch x.val hx).mp x.property
    simp only [dite_eq_left hm, mem_preimage]
    exact e.map_source hx
  map_target' := by
    intro y hy
    have hm := (hmatch (e.symm y.val) (e.map_target hy)).mpr
      ((e.right_inv hy).symm ▸ y.property)
    simp only [dite_eq_left hm, mem_preimage]
    exact e.map_target hy
  left_inv' := by
    intro x hx
    have hm := (hmatch x.val hx).mp x.property
    have hi : e.symm (e x.val) ∈ A := (e.left_inv hx).symm ▸ x.property
    rw [dite_eq_left hm, dite_eq_left hi]
    exact Subtype.ext (e.left_inv hx)
  right_inv' := by
    intro y hy
    have hm := (hmatch (e.symm y.val) (e.map_target hy)).mpr
      ((e.right_inv hy).symm ▸ y.property)
    have hi : e (e.symm y.val) ∈ B := (e.right_inv hy).symm ▸ y.property
    rw [dite_eq_left hm, dite_eq_left hi]
    exact Subtype.ext (e.right_inv hy)
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_subtype_val
  continuousOn_toFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
    intro x hx
    simp only [Function.comp_apply, dite_eq_left ((hmatch x.val hx).mp x.property)]
  continuousOn_invFun := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
    intro y hy
    have hm := (hmatch (e.symm y.val) (e.map_target hy)).mpr
      ((e.right_inv hy).symm ▸ y.property)
    simp only [Function.comp_apply, dite_eq_left hm]

lemma restrictNativeSubspaces_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (A : Set X) (B : Set Y)
    [Nonempty A] [Nonempty B] (hm : ∀ x ∈ e.source, x ∈ A ↔ e x ∈ B)
    (x : A) (hx : x.val ∈ e.source) :
    (restrictNativeSubspaces e A B hm x).val = e x.val := by
  change (if h : e x.val ∈ B then (⟨e x.val, h⟩ : B) else Classical.arbitrary B).val = _
  rw [dite_eq_left ((hm x.val hx).mp x.property)]

/-- Positive affine normal/tangent coordinates; both directions are explicit. -/
def affineBoundaryPlane (a b c : ℝ) (hd : a ^ 2 + b ^ 2 ≠ 0) : ℂ ≃ₜ ℂ where
  toFun w := ⟨-(c + a * w.re + b * w.im), b * w.re - a * w.im⟩
  invFun v := ⟨(-a * (v.re + c) + b * v.im) / (a ^ 2 + b ^ 2),
    (-b * (v.re + c) - a * v.im) / (a ^ 2 + b ^ 2)⟩
  left_inv w := by
    apply Complex.ext <;> dsimp only
    all_goals field_simp
    all_goals ring
  right_inv w := by
    apply Complex.ext <;> dsimp only
    all_goals field_simp
    all_goals ring
  continuous_toFun := by
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun w : ℂ => (-(c + a * w.re + b * w.im), b * w.re - a * w.im)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  continuous_invFun := by
    change Continuous (Complex.equivRealProdCLM.symm ∘ (fun v : ℂ =>
      ((-a * (v.re + c) + b * v.im) / (a ^ 2 + b ^ 2),
        (-b * (v.re + c) - a * v.im) / (a ^ 2 + b ^ 2))))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

@[simp] lemma affineBoundaryPlane_apply (a b c : ℝ)
    (hd : a ^ 2 + b ^ 2 ≠ 0) (w : ℂ) :
    affineBoundaryPlane a b c hd w =
      ⟨-(c + a * w.re + b * w.im), b * w.re - a * w.im⟩ := rfl

lemma affine_scalar_coordinates (f : ℂ →ᴬ[ℝ] ℝ) (w : ℂ) :
    f w = f 0 + f.contLinear 1 * w.re + f.contLinear Complex.I * w.im := by
  have h := f.contLinear_map_vsub w 0
  have he : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  change f.contLinear (w - 0) = f w - f 0 at h
  rw [sub_zero] at h
  conv_lhs at h => rw [he, map_add, map_smul, map_smul]
  change w.re * f.contLinear 1 + w.im * f.contLinear Complex.I = f w - f 0 at h
  linarith

lemma affine_boundary_coefficients_pos (f : ℂ →ᴬ[ℝ] ℝ) (c z : ℂ)
    (hc : f c < 0) (hz : f z = 0) : 0 < f.contLinear 1 ^ 2 + f.contLinear Complex.I ^ 2 := by
  have h0 := affine_scalar_coordinates f c
  have h1 := affine_scalar_coordinates f z
  by_contra hn
  have ha : f.contLinear 1 = 0 := by nlinarith [sq_nonneg (f.contLinear Complex.I)]
  have hb : f.contLinear Complex.I = 0 := by nlinarith [sq_nonneg (f.contLinear 1)]
  simp only [ha, hb, zero_mul, add_zero] at h0 h1
  linarith

lemma affineBoundaryPlane_re (f : ℂ →ᴬ[ℝ] ℝ)
    (hd : f.contLinear 1 ^ 2 + f.contLinear Complex.I ^ 2 ≠ 0) (w : ℂ) :
    (affineBoundaryPlane (f.contLinear 1) (f.contLinear Complex.I) (f 0) hd w).re = -f w := by
  rw [affine_scalar_coordinates f w]
  rfl

/-- Finite triangle orientations are preserved by the actual positive affine chart. -/
lemma affineBoundaryPlane_orient (a b c : ℝ) (hd : a ^ 2 + b ^ 2 ≠ 0) (u v w : ℂ) :
    orient (affineBoundaryPlane a b c hd u) (affineBoundaryPlane a b c hd v)
      (affineBoundaryPlane a b c hd w) = (a ^ 2 + b ^ 2) * orient u v w := by
  simp only [affineBoundaryPlane_apply, orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Normal-first complex halfplane, with the genuine standard halfspace model. -/
def normalComplexHalfPlane : {w : ℂ | 0 ≤ w.re} ≃ₜ EuclideanHalfSpace 2 where
  toFun w := ⟨WithLp.toLp 2 ![w.val.re, w.val.im], w.property⟩
  invFun v := ⟨⟨v.val 0, v.val 1⟩, v.property⟩
  left_inv w := by exact Subtype.ext (Complex.ext rfl rfl)
  right_inv v := by
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (Complex.equivRealProdCLM.symm ∘
      (fun v : EuclideanHalfSpace 2 => (v.val 0, v.val 1)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- A true boundary halfspace chart on this SAME Q. Its ambient extension is
an actual covering local inverse followed by Klein and a positive affine map. -/
theorem exists_compactConvex_boundary_chart (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (p : Space Γ C) (hp : p ∈ boundary Γ C) :
    ∃ (z : ℍ) (f : ℂ →ᴬ[ℝ] ℝ)
      (hd : f.contLinear 1 ^ 2 + f.contLinear Complex.I ^ 2 ≠ 0)
      (e : OpenPartialHomeomorph (Space Γ C) (EuclideanHalfSpace 2)),
      OrbitSurface.projection Γ z = p.val ∧ p ∈ e.source ∧
      (∀ y ∈ e.source, (e y).val 0 = 0 ↔ y ∈ boundary Γ C) ∧
      (∀ y ∈ e.source, y.val ∈ (OrbitSurface.localInverse Γ z).source ∧
        OrbitSurface.projection Γ ((OrbitSurface.localInverse Γ z) y.val) = y.val ∧
        (e y).val 0 =
          (affineBoundaryPlane (f.contLinear 1) (f.contLinear Complex.I) (f 0) hd
            (klein ((OrbitSurface.localInverse Γ z) y.val))).re ∧
        (e y).val 1 =
          (affineBoundaryPlane (f.contLinear 1) (f.contLinear Complex.I) (f 0) hd
            (klein ((OrbitSurface.localInverse Γ z) y.val))).im) := by
  classical
  obtain ⟨z, hzC, hzp⟩ := p.property
  have hzfront : z ∈ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    change OrbitSurface.projection Γ z ∈ frontier (imageDomain Γ C)
    rw [hzp]
    exact hp
  obtain ⟨P, r, hr, hzP, hP, hfneg, hfz0, _, hhalf⟩ :=
    exists_actual_boundary_halfplane_germ C o hc hconv ho hgeo z hzfront
  let f := centerOrientedAffine (boundaryAxisAffine P) (klein o)
  have hfz : f (klein z) = 0 := hfz0
  have hdpos := affine_boundary_coefficients_pos f (klein o) (klein z) hfneg hfz
  let hd := hdpos.ne'
  let E := affineBoundaryPlane (f.contLinear 1) (f.contLinear Complex.I) (f 0) hd
  let k : OpenPartialHomeomorph ℍ ℂ := klein_chart_openEmbedding.toOpenPartialHomeomorph klein
  let l := OrbitSurface.localInverse Γ z
  let a := (l.trans k).trans (OpenPartialHomeomorph.ofSet (ball (klein z) r) isOpen_ball)
  let e0 := a.transHomeomorph E
  have hlp : OrbitSurface.projection Γ z ∈ l.source := by
    exact (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph
      |>.apply_self_mem_localInverseAt_source
  have hlz : l (OrbitSurface.projection Γ z) = z := by
    exact (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.localInverseAt_apply_self
  have hp0 : p.val ∈ e0.source := by
    change p.val ∈ a.source
    rw [← hzp]
    refine ⟨⟨hlp, mem_univ _⟩, ?_⟩
    change klein (l (OrbitSurface.projection Γ z)) ∈ ball (klein z) r
    rw [hlz]
    exact mem_ball_self hr
  have hmatch : ∀ y ∈ e0.source, y ∈ imageDomain Γ C ↔ e0 y ∈ {w : ℂ | 0 ≤ w.re} := by
    intro y hy
    have hya : y ∈ l.source := hy.1.1
    have hyball : klein (l y) ∈ ball (klein z) r := hy.2
    have hπ : OrbitSurface.projection Γ (l y) = y := by
      simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hya
    have he : (e0 y).re = -f (klein (l y)) := by
      change (E (klein (l y))).re = _
      exact affineBoundaryPlane_re f hd _
    rw [mem_ofPred_eq, he, neg_nonneg]
    have hpre : y ∈ imageDomain Γ C ↔ l y ∈ C := by
      have hh : l y ∈ OrbitSurface.projection Γ ⁻¹' imageDomain Γ C ↔ l y ∈ C := by
        rw [preimage_imageDomain Γ C hInv]
      change OrbitSurface.projection Γ (l y) ∈ imageDomain Γ C ↔ l y ∈ C at hh
      rwa [hπ] at hh
    rw [hpre]
    have hm : l y ∈ C ↔ klein (l y) ∈ klein '' C := by
      exact ⟨fun h => ⟨l y, h, rfl⟩, fun ⟨w, hw, he⟩ => klein_injective he ▸ hw⟩
    exact hm.trans (hhalf _ hyball)
  let : Nonempty (Space Γ C) := ⟨p⟩
  let : Nonempty {w : ℂ | 0 ≤ w.re} := ⟨⟨0, by simp⟩⟩
  let er := restrictNativeSubspaces e0 (imageDomain Γ C) {w : ℂ | 0 ≤ w.re} hmatch
  let e := er.transHomeomorph normalComplexHalfPlane
  refine ⟨z, f, hd, e, hzp, hp0, ?_, ?_⟩
  · intro y hy
    have he := restrictNativeSubspaces_val e0 (imageDomain Γ C)
      {w : ℂ | 0 ≤ w.re} hmatch y hy
    have hya : y.val ∈ l.source := hy.1.1
    have hπ : OrbitSurface.projection Γ (l y.val) = y.val := by
      simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hya
    change (er y).val.re = 0 ↔ y ∈ boundary Γ C
    rw [he]
    change (E (klein (l y.val))).re = 0 ↔ _
    rw [affineBoundaryPlane_re f hd, neg_eq_zero, centerOrientedAffine_zero,
      boundaryAxisAffine_zero_iff]
    change l y.val ∈ range (Axial.conjugateAxis P) ↔ y.val ∈ frontier (imageDomain Γ C)
    have hfront : y.val ∈ frontier (imageDomain Γ C) ↔ l y.val ∈ frontier C := by
      have hh : l y.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) ↔
          l y.val ∈ frontier C := by rw [preimage_frontier Γ C hInv]
      change OrbitSurface.projection Γ (l y.val) ∈ frontier (imageDomain Γ C) ↔ _ at hh
      rwa [hπ] at hh
    rw [hfront]
    constructor
    · exact fun h => hP h
    · intro hyfront
      have hyball : klein (l y.val) ∈ ball (klein z) r := hy.2
      have hval := (hhalf _ hyball).mp ⟨_, (frontier_subset_iff_isClosed.mpr hc) hyfront, rfl⟩
      exact (boundaryAxisAffine_zero_iff P _).mp
        ((centerOrientedAffine_zero _ _ _).mp (by
          by_contra hne
          have hlt : f (klein (l y.val)) < 0 := lt_of_le_of_ne hval hne
          have hin : l y.val ∈ interior C := by
            have hlocal : ball (klein z) r ∩ {w | f w < 0} ⊆ klein '' C := by
              intro w hw
              exact (hhalf w hw.1).mpr hw.2.le
            have hkI : klein (l y.val) ∈ interior (klein '' C) :=
              interior_mono hlocal (by
                rw [(isOpen_ball.inter (isOpen_lt f.continuous continuous_const)).interior_eq]
                exact ⟨hyball, hlt⟩)
            change l y.val ∈ klein ⁻¹' interior (klein '' C) at hkI
            rwa [preimage_interior_klein_image] at hkI
          exact disjoint_interior_frontier.le_bot ⟨hin, hyfront⟩))
  · intro y hy
    refine ⟨hy.1.1, ?_, ?_, ?_⟩
    · simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hy.1.1
    · exact congrArg Complex.re (restrictNativeSubspaces_val e0 (imageDomain Γ C)
        {w : ℂ | 0 ≤ w.re} hmatch y hy)
    · exact congrArg Complex.im (restrictNativeSubspaces_val e0 (imageDomain Γ C)
        {w : ℂ | 0 ≤ w.re} hmatch y hy)

/-- A real disk chart takes values strictly inside the same halfspace, using
only a positive affine translation of the genuine Klein coordinates. -/
theorem exists_compactConvex_interior_chart (p : Space Γ C)
    (hp : p.val ∈ interior (imageDomain Γ C)) :
    ∃ (z : ℍ) (e : OpenPartialHomeomorph (Space Γ C) (EuclideanHalfSpace 2)),
      OrbitSurface.projection Γ z = p.val ∧ p ∈ e.source ∧
      (∀ y ∈ e.source, (e y).val 0 = 0 ↔ y ∈ boundary Γ C) ∧
      (∀ y ∈ e.source, y.val ∈ (OrbitSurface.localInverse Γ z).source ∧
        OrbitSurface.projection Γ ((OrbitSurface.localInverse Γ z) y.val) = y.val ∧
        (e y).val 0 =
          (affineBoundaryPlane (-1) 0 (-2) (by norm_num)
            (klein ((OrbitSurface.localInverse Γ z) y.val))).re ∧
        (e y).val 1 =
          (affineBoundaryPlane (-1) 0 (-2) (by norm_num)
            (klein ((OrbitSurface.localInverse Γ z) y.val))).im) := by
  classical
  obtain ⟨z, _, hzp⟩ := p.property
  let E := affineBoundaryPlane (-1) 0 (-2) (by norm_num)
  let k : OpenPartialHomeomorph ℍ ℂ := klein_chart_openEmbedding.toOpenPartialHomeomorph klein
  let l := OrbitSurface.localInverse Γ z
  let a := (l.trans k).restr (interior (imageDomain Γ C))
  let e0 := a.transHomeomorph E
  have hlp : OrbitSurface.projection Γ z ∈ l.source := by
    exact (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph
      |>.apply_self_mem_localInverseAt_source
  have hp0 : p.val ∈ e0.source := by
    change p.val ∈ (l.trans k).source ∩ interior (interior (imageDomain Γ C))
    rw [interior_interior]
    exact ⟨⟨hzp ▸ hlp, mem_univ _⟩, hp⟩
  have hpos (y : OrbitSurface Γ) : 0 < (E (klein (l y))).re := by
    have hh := (abs_lt.mp ((Complex.abs_re_le_norm (klein (l y))).trans_lt
      (klein_norm_lt_one (l y)))).1
    change 0 < -(-2 + -1 * (klein (l y)).re + 0 * (klein (l y)).im)
    linarith
  have hsource (y : OrbitSurface Γ) (hy : y ∈ e0.source) :
      y ∈ l.source ∧ y ∈ interior (imageDomain Γ C) := by
    change y ∈ (l.trans k).source ∩ interior (interior (imageDomain Γ C)) at hy
    rw [interior_interior] at hy
    exact ⟨hy.1.1, hy.2⟩
  have hmatch : ∀ y ∈ e0.source, y ∈ imageDomain Γ C ↔ e0 y ∈ {w : ℂ | 0 ≤ w.re} := by
    intro y hy
    change y ∈ imageDomain Γ C ↔ 0 ≤ (E (klein (l y))).re
    exact iff_of_true (interior_subset (hsource y hy).2) (hpos y).le
  let : Nonempty (Space Γ C) := ⟨p⟩
  let : Nonempty {w : ℂ | 0 ≤ w.re} := ⟨⟨0, by simp⟩⟩
  let er := restrictNativeSubspaces e0 (imageDomain Γ C) {w : ℂ | 0 ≤ w.re} hmatch
  let e := er.transHomeomorph normalComplexHalfPlane
  refine ⟨z, e, hzp, hp0, ?_, ?_⟩
  · intro y hy
    have he := restrictNativeSubspaces_val e0 (imageDomain Γ C)
      {w : ℂ | 0 ≤ w.re} hmatch y hy
    change (er y).val.re = 0 ↔ y.val ∈ frontier (imageDomain Γ C)
    rw [he]
    exact iff_of_false (ne_of_gt (hpos y.val))
      (fun h => disjoint_interior_frontier.le_bot ⟨(hsource y.val hy).2, h⟩)
  · intro y hy
    refine ⟨(hsource y.val hy).1, ?_, ?_, ?_⟩
    · simpa only [l, OrbitSurface.localInverse_symm] using
        l.left_inv (hsource y.val hy).1
    · exact congrArg Complex.re (restrictNativeSubspaces_val e0 (imageDomain Γ C)
        {w : ℂ | 0 ≤ w.re} hmatch y hy)
    · exact congrArg Complex.im (restrictNativeSubspaces_val e0 (imageDomain Γ C)
        {w : ℂ | 0 ≤ w.re} hmatch y hy)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Genuine deck transformations preserve the orientation of actual Klein triples.
This is the proved projective determinant identity, not a Euclidean-angle claim. -/
lemma actual_deck_klein_orient_pos_iff (γ : Γ) (u v w : ℍ) :
    0 < orient (klein (γ • u)) (klein (γ • v)) (klein (γ • w)) ↔
      0 < orient (klein u) (klein v) (klein w) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  have hu := kleinActionDenom_pos g _ (klein_norm_lt_one u)
  have hv := kleinActionDenom_pos g _ (klein_norm_lt_one v)
  have hw := kleinActionDenom_pos g _ (klein_norm_lt_one w)
  have h := idealFrame_cross_action_identity g (klein u) (klein v) (klein w)
    hu.ne' hv.ne' hw.ne'
  have hg : g.val.det = 1 := by simp [g]
  rw [kleinAction_klein, kleinAction_klein, kleinAction_klein, hg] at h
  change _ * _ * _ * orient (klein (γ • u)) (klein (γ • v)) (klein (γ • w)) =
    8 * 1 ^ 3 * orient (klein u) (klein v) (klein w) at h
  have hprod := mul_pos (mul_pos hu hv) hw
  constructor
  · intro hafter
    have hh := mul_pos hprod hafter
    rw [h] at hh
    nlinarith
  · intro hbefore
    have hh : 0 < 8 * 1 ^ 3 * orient (klein u) (klein v) (klein w) := by positivity
    rw [← h] at hh
    exact (mul_pos_iff_of_pos_left hprod).mp hh

lemma positive_affineBoundaryPlane_orient_iff (a b c : ℝ)
    (hd : a ^ 2 + b ^ 2 ≠ 0) (u v w : ℂ) :
    0 < orient (affineBoundaryPlane a b c hd u) (affineBoundaryPlane a b c hd v)
      (affineBoundaryPlane a b c hd w) ↔ 0 < orient u v w := by
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) hd.symm
  rw [affineBoundaryPlane_orient]
  exact mul_pos_iff_of_pos_left hpos

/-- Two actual local lifts differ by ONE deck element on a neighborhood. A deck
integer/global overlap constant is not assumed. -/
lemma actual_localInverse_deck_germ (a b : ℍ) (p : OrbitSurface Γ)
    (ha : p ∈ (OrbitSurface.localInverse Γ a).source)
    (hb : p ∈ (OrbitSurface.localInverse Γ b).source) :
    ∃ (γ : Γ) (U : Set (OrbitSurface Γ)), IsOpen U ∧ p ∈ U ∧
      U ⊆ (OrbitSurface.localInverse Γ a).source ∩ (OrbitSurface.localInverse Γ b).source ∧
      ∀ y ∈ U, (OrbitSurface.localInverse Γ b) y = γ • (OrbitSurface.localInverse Γ a) y := by
  let l := OrbitSurface.localInverse Γ a
  let k := OrbitSurface.localInverse Γ b
  have hπl : ∀ y ∈ l.source, OrbitSurface.projection Γ (l y) = y := by
    intro y hy
    simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hy
  have hπk : ∀ y ∈ k.source, OrbitSurface.projection Γ (k y) = y := by
    intro y hy
    simpa only [k, OrbitSurface.localInverse_symm] using k.left_inv hy
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ (l p) (k p)).mp
    ((hπl p ha).trans (hπk p hb).symm)
  have htarget : γ • l p ∈ k.target := hγ.symm ▸ k.map_source hb
  have hc : ContinuousAt (fun y => γ • l y) p :=
    (OrbitSurface.isometry_action Γ γ).continuous.continuousAt.comp (l.continuousAt ha)
  have hev : ∀ᶠ y in 𝓝 p, k y = γ • l y := by
    filter_upwards [l.open_source.mem_nhds ha, k.open_source.mem_nhds hb,
      hc (k.open_target.mem_nhds htarget)] with y hyl _ hyk
    have hh := k.right_inv hyk
    simpa only [k, OrbitSurface.localInverse_symm, OrbitSurface.projection_smul,
      hπl y hyl] using hh
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.mem_nhds_iff.mp hev
  refine ⟨γ, V ∩ (l.source ∩ k.source), hVo.inter (l.open_source.inter k.open_source),
    ⟨hpV, ha, hb⟩, inter_subset_right, ?_⟩
  intro y hy
  exact hV hy.1

/-- Explicit positive affine Klein charts have orientation-preserving local
transitions on the original quotient. The statement concerns actual chart germs. -/
theorem actual_positiveKlein_coordinate_orientation_germ
    (a b : ℍ) (p : OrbitSurface Γ)
    (ha : p ∈ (OrbitSurface.localInverse Γ a).source)
    (hb : p ∈ (OrbitSurface.localInverse Γ b).source)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (hd₁ : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (hd₂ : a₂ ^ 2 + b₂ ^ 2 ≠ 0) :
    ∃ U : Set (OrbitSurface Γ), IsOpen U ∧ p ∈ U ∧
      U ⊆ (OrbitSurface.localInverse Γ a).source ∩ (OrbitSurface.localInverse Γ b).source ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U,
        (0 < orient
          (affineBoundaryPlane a₁ b₁ c₁ hd₁ (klein ((OrbitSurface.localInverse Γ a) u)))
          (affineBoundaryPlane a₁ b₁ c₁ hd₁ (klein ((OrbitSurface.localInverse Γ a) v)))
          (affineBoundaryPlane a₁ b₁ c₁ hd₁ (klein ((OrbitSurface.localInverse Γ a) w)))) ↔
        (0 < orient
          (affineBoundaryPlane a₂ b₂ c₂ hd₂ (klein ((OrbitSurface.localInverse Γ b) u)))
          (affineBoundaryPlane a₂ b₂ c₂ hd₂ (klein ((OrbitSurface.localInverse Γ b) v)))
          (affineBoundaryPlane a₂ b₂ c₂ hd₂ (klein ((OrbitSurface.localInverse Γ b) w)))) := by
  obtain ⟨γ, U, hU, hpU, hsub, heq⟩ := actual_localInverse_deck_germ Γ a b p ha hb
  refine ⟨U, hU, hpU, hsub, ?_⟩
  intro u hu v hv w hw
  rw [positive_affineBoundaryPlane_orient_iff, positive_affineBoundaryPlane_orient_iff,
    heq u hu, heq v hv, heq w hw]
  exact (actual_deck_klein_orient_pos_iff Γ γ _ _ _).symm

/-- The actual complex coordinates of a halfspace point, with the normal coordinate first. -/
def halfPlaneComplex (v : EuclideanHalfSpace 2) : ℂ := ⟨v.val 0, v.val 1⟩

/-- Only genuine covering-lift/Klein/positive-affine charts enter this atlas.
The zero-layer predicate is verified for each constructed chart below. -/
def compactConvexPositiveHalfPlaneAtlas :
    Set (OpenPartialHomeomorph (Space Γ C) (EuclideanHalfSpace 2)) :=
  {e | (∀ y ∈ e.source, (e y).val 0 = 0 ↔ y ∈ boundary Γ C) ∧
    ∃ (z : ℍ) (a b c : ℝ) (hd : a ^ 2 + b ^ 2 ≠ 0),
      ∀ y ∈ e.source, y.val ∈ (OrbitSurface.localInverse Γ z).source ∧
        OrbitSurface.projection Γ ((OrbitSurface.localInverse Γ z) y.val) = y.val ∧
        (e y).val 0 = (affineBoundaryPlane a b c hd
          (klein ((OrbitSurface.localInverse Γ z) y.val))).re ∧
        (e y).val 1 = (affineBoundaryPlane a b c hd
          (klein ((OrbitSurface.localInverse Γ z) y.val))).im}

/-- The ordinary actual-domain hypotheses construct every chart needed to cover Q. -/
theorem compactConvexPositiveHalfPlaneChart_exists (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (p : Space Γ C) :
    ∃ e ∈ compactConvexPositiveHalfPlaneAtlas Γ C, p ∈ e.source := by
  classical
  by_cases hp : p ∈ boundary Γ C
  · obtain ⟨z, f, hd, e, _, hsource, hzero, hcoords⟩ :=
      exists_compactConvex_boundary_chart Γ C o hInv hc hconv ho hgeo p hp
    exact ⟨e, ⟨hzero, z, f.contLinear 1, f.contLinear Complex.I, f 0, hd, hcoords⟩,
      hsource⟩
  · have hpI : p.val ∈ interior (imageDomain Γ C) := by
      by_contra hn
      exact hp ⟨subset_closure p.property, hn⟩
    obtain ⟨z, e, _, hsource, hzero, hcoords⟩ :=
      exists_compactConvex_interior_chart Γ C p hpI
    exact ⟨e, ⟨hzero, z, -1, 0, -2, by norm_num, hcoords⟩, hsource⟩

/-- A named genuine charted space on the original restricted quotient and its
original topology; no ambient atlas is overwritten. -/
@[instance_reducible]
def compactConvexPositiveHalfPlaneChartedSpace (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) : ChartedSpace (EuclideanHalfSpace 2) (Space Γ C) where
  atlas := compactConvexPositiveHalfPlaneAtlas Γ C
  chartAt p := (compactConvexPositiveHalfPlaneChart_exists Γ C o hInv hc hconv ho hgeo p).choose
  mem_chart_source p :=
    (compactConvexPositiveHalfPlaneChart_exists Γ C o hInv hc hconv ho hgeo p).choose_spec.2
  chart_mem_atlas p :=
    (compactConvexPositiveHalfPlaneChart_exists Γ C o hInv hc hconv ho hgeo p).choose_spec.1

theorem compactConvexPositiveHalfPlaneIsManifoldZero (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) :
    letI := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 (Space Γ C) := by
  let := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
  infer_instance

/-- The selected charts, not arbitrary charts in a maximal C⁰ atlas, detect the
original ambient physical boundary. The CW seams are absent from this predicate. -/
theorem compactConvex_selected_chart_zero_iff (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (p : Space Γ C) :
    letI := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
    (chartAt (EuclideanHalfSpace 2) p p).val 0 = 0 ↔ p ∈ boundary Γ C := by
  let := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
  exact (chart_mem_atlas (EuclideanHalfSpace 2) p).1 p
    (mem_chart_source (EuclideanHalfSpace 2) p)

/-- These SAME native charts have positively oriented transition germs. This is
an actual neighborhood/triple statement, not an asserted orientability field. -/
theorem compactConvex_native_atlas_orientation_germ
    (e e' : OpenPartialHomeomorph (Space Γ C) (EuclideanHalfSpace 2))
    (he : e ∈ compactConvexPositiveHalfPlaneAtlas Γ C)
    (he' : e' ∈ compactConvexPositiveHalfPlaneAtlas Γ C)
    (p : Space Γ C) (hp : p ∈ e.source) (hp' : p ∈ e'.source) :
    ∃ U : Set (Space Γ C), IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∩ e'.source ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ w ∈ U,
        (0 < orient (halfPlaneComplex (e u)) (halfPlaneComplex (e v))
          (halfPlaneComplex (e w))) ↔
        (0 < orient (halfPlaneComplex (e' u)) (halfPlaneComplex (e' v))
          (halfPlaneComplex (e' w))) := by
  obtain ⟨a, a₁, b₁, c₁, hd₁, hec⟩ := he.2
  obtain ⟨b, a₂, b₂, c₂, hd₂, hec'⟩ := he'.2
  obtain ⟨V, hV, hpV, _, hpos⟩ := actual_positiveKlein_coordinate_orientation_germ Γ
    a b p.val (hec p hp).1 (hec' p hp').1 a₁ b₁ c₁ a₂ b₂ c₂ hd₁ hd₂
  let U : Set (Space Γ C) := Subtype.val ⁻¹' V ∩ (e.source ∩ e'.source)
  refine ⟨U, (hV.preimage continuous_subtype_val).inter (e.open_source.inter e'.open_source),
    ⟨hpV, hp, hp'⟩, inter_subset_right, ?_⟩
  have hval (y : Space Γ C) (hy : y ∈ e.source) : halfPlaneComplex (e y) =
      affineBoundaryPlane a₁ b₁ c₁ hd₁ (klein ((OrbitSurface.localInverse Γ a) y.val)) :=
    Complex.ext (hec y hy).2.2.1 (hec y hy).2.2.2
  have hval' (y : Space Γ C) (hy : y ∈ e'.source) : halfPlaneComplex (e' y) =
      affineBoundaryPlane a₂ b₂ c₂ hd₂ (klein ((OrbitSurface.localInverse Γ b) y.val)) :=
    Complex.ext (hec' y hy).2.2.1 (hec' y hy).2.2.2
  intro u hu v hv w hw
  rw [hval u hu.2.1, hval v hv.2.1, hval w hw.2.1,
    hval' u hu.2.2, hval' v hv.2.2, hval' w hw.2.2]
  exact hpos u.val hu.1 v.val hv.1 w.val hw.1

/-- Normal compact-convex data on the original Q supply connectedness, original
H₀, absence of actual parabolic cusp classes, and the true physical-boundary
atlas. This constructs no genus or bordered-interface witness. -/
theorem actual_compact_convex_surface_topology (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    PathConnectedSpace (Space Γ C) ∧
      Module.finrank ℚ (WP.Topology.RationalHomology.group (Space Γ C) 0) = 1 ∧
      (∀ γ : Γ, γ ≠ 1 → 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) ∧
      IsEmpty (ParabolicCuspClass Γ) ∧
      (compactBoundaryCatalog Γ C hInv hc hgeo hQ).card =
        Nat.card (ConnectedComponents (boundary Γ C)) ∧
      letI := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
      IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 (Space Γ C) ∧
        ∀ p : Space Γ C, (chartAt (EuclideanHalfSpace 2) p p).val 0 = 0 ↔ p ∈ boundary Γ C := by
  refine ⟨pathConnectedSpace_compactConvexQuotient Γ C o hInv hconv ho hQ,
    finrank_compactConvexRationalH0 Γ C o hInv hconv ho hQ,
    nonidentity_abs_trace_gt_two Γ C o hInv hconv (interior_subset ho) hQ,
    isEmpty_parabolicCuspClass Γ C o hInv hconv (interior_subset ho) hQ,
    card_compactBoundaryCatalog Γ C hInv hc hgeo hQ,
    compactConvexPositiveHalfPlaneIsManifoldZero Γ C o hInv hc hconv ho hgeo, ?_⟩
  intro p
  exact compactConvex_selected_chart_zero_iff Γ C o hInv hc hconv ho hgeo p


/-- Exact model-boundary detection in the selected native charts of the original Q. -/
theorem compactConvex_model_boundary_iff (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (p : Space Γ C) :
    letI := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
    extChartAt (modelWithCornersEuclideanHalfSpace 2) p p ∈
      frontier (range (modelWithCornersEuclideanHalfSpace 2)) ↔ p ∈ boundary Γ C := by
  let := compactConvexPositiveHalfPlaneChartedSpace Γ C o hInv hc hconv ho hgeo
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (chartAt (EuclideanHalfSpace 2) p p).val 0 ↔ p ∈ boundary Γ C
  rw [eq_comm]
  exact compactConvex_selected_chart_zero_iff Γ C o hInv hc hconv ho hgeo p

/-- Boundary components have the actual original primitive trace and length,
and an embedded AddCircle parameter with the unchanged orbit projection values. -/
theorem compactConvex_boundary_circle_same_geometry (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
    (c : BoundaryPrimitiveClass Γ C) :
    {z : boundary Γ C | z.val.val ∈ Classes.trace Γ c.val} =
        connectedComponent (boundaryClassPoint Γ C hInv hc c) ∧
      Subtype.val '' (primitiveGeometryOfCompactDomain Γ C hInv hc hconv
        ⟨o, ho⟩ hgeo hQ).trace c.val = Classes.trace Γ c.val ∧
      ∃ e : AddCircle ((primitiveGeometryOfCompactDomain Γ C hInv hc hconv
          ⟨o, ho⟩ hgeo hQ).length c.val) ≃ₜ
          boundaryLineTrace Γ C hInv hc (classAxisFrame Γ c.val),
        ∀ t : ℝ, (e (t : AddCircle ((primitiveGeometryOfCompactDomain Γ C hInv hc hconv
          ⟨o, ho⟩ hgeo hQ).length c.val))).val.val.val =
            OrbitSurface.projection Γ (Axial.conjugateAxis (classAxisFrame Γ c.val) t) := by
  refine ⟨boundaryClassTrace_component Γ C hInv hc hgeo c,
    compactPrimitiveGeometry_trace Γ C hInv hc hconv ⟨o, ho⟩ hgeo hQ c.val, ?_⟩
  simpa only [compactPrimitiveGeometry_length] using
    boundary_class_circle Γ C hInv hc hgeo hQ c

end WP.Geometry.HyperbolicModel.ConvexDomain
