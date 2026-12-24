import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Boundary

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open ConvexDomain Axial WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicCollar

lemma exists_norm_circle_frame (r : ℝ) (hr : 0<r) :
    ∃ P : SL(2,ℝ),range (conjugateAxis P)={z : ℍ | ‖(z:ℂ)‖=r} := by
  let P := endpointFrame (-r) r (by linarith : -r<r)
  refine ⟨P,?_⟩
  rw [range_endpointFrame_axis]
  ext z
  have hn : ‖(z:ℂ)‖^2=z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    ring
  constructor
  · intro h
    apply (sq_eq_sq₀ (norm_nonneg (z:ℂ)) hr.le).mp
    change (z.re- -r)*(z.re-r)+z.im^2=0 at h
    nlinarith
  · intro h
    change (z.re- -r)*(z.re-r)+z.im^2=0
    change ‖(z:ℂ)‖=r at h
    rw [h] at hn
    nlinarith

lemma isometric_line_eq_axis_of_two_points (a : ℝ → ℍ) (ha : Isometry a)
    (Q : SL(2,ℝ)) (p q : ℍ) (hpq : p≠q)
    (hpa : p∈range a) (hqa : q∈range a)
    (hpQ : p∈range (conjugateAxis Q)) (hqQ : q∈range (conjugateAxis Q)) :
    range a=range (conjugateAxis Q) := by
  obtain ⟨P,hP⟩ := exists_frame_range a ha
  obtain ⟨u,hu⟩ := hP.subset hpa
  obtain ⟨v,hv⟩ := hP.subset hqa
  obtain ⟨r,hr⟩ := hpQ
  obtain ⟨s,hs⟩ := hqQ
  have huv : u≠v := by
    intro h
    exact hpq (hu.symm.trans ((congrArg (conjugateAxis P) h).trans hv))
  have hrs : r≠s := by
    intro h
    exact hpq (hr.symm.trans ((congrArg (conjugateAxis Q) h).trans hs))
  have hPQ := geodesicLine_subset_of_two_points P Q huv (by rw [hu];exact ⟨r,hr⟩) (by rw [hv];exact ⟨s,hs⟩)
  have hQP := geodesicLine_subset_of_two_points Q P hrs
    (hr.symm ▸ hP.subset hpa) (hs.symm ▸ hP.subset hqa)
  exact hP.trans (hPQ.antisymm hQP)

lemma point_in_composed_circle (P Q : SL(2,ℝ)) (r : ℝ)
    (hQ : range (conjugateAxis Q)={z : ℍ | ‖(z:ℂ)‖=r})
    (x : ℍ) (hx : ‖((P⁻¹ • x:ℍ):ℂ)‖=r) : x∈range (conjugateAxis (P*Q)) := by
  obtain ⟨t,ht⟩ := hQ.symm.subset hx
  refine ⟨t,?_⟩
  calc
    conjugateAxis (P*Q) t=P • conjugateAxis Q t := mul_smul P Q (axis t)
    _=P • (P⁻¹ • x) := congrArg (fun z : ℍ => P • z) ht
    _=x := smul_inv_smul P x

variable (Δ : Subgroup SL(2,ℝ)) [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)

omit [IsCancelSMul Δ ℍ] in
lemma endpoint_return_preserves_line_of_translated_start_min
    (C D : selectedComponents Δ F z)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hC : a 0∈componentClosure Δ F C.val) (hD : a ℓ∈componentClosure Δ F D.val)
    (hMinCD : ∀ x∈componentClosure Δ F C.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hMinTranslate : ∀ (δ : Δ) (E : selectedComponents Δ F z),
      E.val = translateComponent Δ F δ C.val → E ≠ D →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (P : SL(2,ℝ)) (u : ℝ) (hx : conjugateAxis P u=a 0)
    (hP : range (conjugateAxis P)⊆componentClosure Δ F C.val)
    (δ : Δ) (hδ : δ • a 0=a ℓ) :
    componentClosure Δ F D.val=(fun x : ℍ => δ • x) '' componentClosure Δ F C.val ∧
      ∀ t : ℝ,(δ:SL(2,ℝ)) • a t∈range a := by
  let E : selectedComponents Δ F z :=
    ⟨translateComponent Δ F δ C.val,selectedComponents_translate Δ F z C.val C.property δ⟩
  have hyE : a ℓ∈componentClosure Δ F E.val := by
    rw [show E.val=translateComponent Δ F δ C.val from rfl,componentClosure_translate]
    exact ⟨a 0,hC,hδ⟩
  have hED : E=D := by
    by_contra hne
    have hm := hMinTranslate δ E rfl hne (a ℓ) hyE (a ℓ) hD
    rw [dist_self] at hm
    exact (not_le_of_gt hℓ) hm
  have hDom : componentClosure Δ F D.val=
      (fun x : ℍ => δ • x) '' componentClosure Δ F C.val := by
    rw [←hED]
    exact componentClosure_translate Δ F δ C.val
  have hxy : dist (a 0) (a ℓ)=ℓ := by
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hℓ]
  have hnormY : ‖((P⁻¹ • a ℓ:ℍ):ℂ)‖=Real.exp u := by
    apply closest_framed_axis_norm P u (a ℓ)
    intro t
    rw [hx,hxy]
    exact hMinCD (conjugateAxis P t) (hP (mem_range_self t)) (a ℓ) hD
  let w : ℍ := δ⁻¹ • a 0
  have hδw : δ • w=a 0 := smul_inv_smul δ (a 0)
  have hdistW : dist (a 0) w=ℓ := by
    have hh := ((isometry_smul ℍ (δ:SL(2,ℝ))).dist_eq (a 0) w).symm
    calc
      _=dist (δ • a 0) (δ • w) := hh
      _=dist (a ℓ) (a 0) := by rw [hδ,hδw]
      _=ℓ := by rw [dist_comm,hxy]
  have hnormW : ‖((P⁻¹ • w:ℍ):ℂ)‖=Real.exp u := by
    apply closest_framed_axis_norm P u w
    intro t
    rw [hx,hdistW]
    have htD : δ • conjugateAxis P t∈componentClosure Δ F D.val :=
      hDom.symm.subset ⟨conjugateAxis P t,hP (mem_range_self t),rfl⟩
    have hm := hMinCD (a 0) hC (δ • conjugateAxis P t) htD
    have he : dist (conjugateAxis P t) w=dist (a 0) (δ • conjugateAxis P t) := by
      have hh := ((isometry_smul ℍ (δ:SL(2,ℝ))).dist_eq (conjugateAxis P t) w).symm
      calc
        _=dist (δ • conjugateAxis P t) (δ • w) := hh
        _=dist (a 0) (δ • conjugateAxis P t) := by rw [hδw,dist_comm]
    rwa [he]
  have hnormX : ‖((P⁻¹ • a 0:ℍ):ℂ)‖=Real.exp u := by
    rw [←hx]
    simp only [conjugateAxis,inv_smul_smul]
    exact norm_axis u
  obtain ⟨Q,hQ⟩ := exists_norm_circle_frame (Real.exp u) (Real.exp_pos u)
  have hxQ := point_in_composed_circle P Q (Real.exp u) hQ (a 0) hnormX
  have hyQ := point_in_composed_circle P Q (Real.exp u) hQ (a ℓ) hnormY
  have hwQ := point_in_composed_circle P Q (Real.exp u) hQ w hnormW
  have hneq : a 0≠a ℓ := by intro h;exact hℓ.ne' (ha.injective h).symm
  have hrange := isometric_line_eq_axis_of_two_points a ha (P*Q) (a 0) (a ℓ) hneq
    (mem_range_self 0) (mem_range_self ℓ) hxQ hyQ
  obtain ⟨v,hv⟩ := hrange.symm.subset hwQ
  have hv0 : v≠0 := by
    intro h
    have hw0 : w=a 0 := by simpa only [h] using hv.symm
    have he : a ℓ=a 0 := by
      calc
        a ℓ=δ • a 0 := hδ.symm
        _=δ • w := by rw [hw0]
        _=a 0 := hδw
    exact hℓ.ne' (ha.injective he)
  refine ⟨hDom,?_⟩
  apply smul_line_preserved_of_two_points a ha δ v hv0
  · rw [show (δ:SL(2,ℝ)) • a 0=a ℓ from hδ]
    exact mem_range_self ℓ
  · have hh : (δ:SL(2,ℝ)) • a v=a 0 := by rw [hv];exact hδw
    rw [hh]
    exact mem_range_self 0

omit [IsCancelSMul Δ ℍ] in
/-- If a closest arc's endpoints have one actual deck identification,
the translated starting component is the endpoint component and that deck
preserves the actual full arc line. The two nearest-foot equations yield
one real common-perpendicular circle; no such identification is postulated. -/
lemma endpoint_return_preserves_line
    (C D : selectedComponents Δ F z) (hCD : C≠D)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0<ℓ)
    (hC : a 0∈componentClosure Δ F C.val) (hD : a ℓ∈componentClosure Δ F D.val)
    (hmin : ∀ E H : selectedComponents Δ F z,E≠H →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y)
    (P : SL(2,ℝ)) (u : ℝ) (hx : conjugateAxis P u=a 0)
    (hP : range (conjugateAxis P)⊆componentClosure Δ F C.val)
    (δ : Δ) (hδ : δ • a 0=a ℓ) :
    componentClosure Δ F D.val=(fun x : ℍ => δ • x) '' componentClosure Δ F C.val ∧
      ∀ t : ℝ,(δ:SL(2,ℝ)) • a t∈range a := by
  exact endpoint_return_preserves_line_of_translated_start_min Δ F z C D a ha ℓ hℓ hC hD
    (hmin C D hCD) (fun _ E _ hne => hmin E D hne) P u hx hP δ hδ

end WP.V5.Stage1.FirstExteriorArc
