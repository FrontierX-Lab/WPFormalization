import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Avoidance
import Papers.WP.Proof.Geometry.ActualConvexBoundaryStabilizers

/-! OWN metric rigidity and shortest-arc self-intersection surgery.
No arc-existence, injectivity or source bad-configuration law is a field. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open ConvexDomain Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

lemma isometric_triangle_eq (a : ℝ → ℍ) (ha : Isometry a) (s r t : ℝ)
    (hr : r∈uIcc s t) : dist (a s) (a r)+dist (a r) (a t)=dist (a s) (a t) := by
  have hb : Wbtw ℝ s r t := mem_segment_iff_wbtw.mp
    (by simpa only [segment_eq_uIcc] using hr)
  simpa only [ha.dist_eq] using dist_add_dist_eq_iff.mpr hb

/-- Equality in the metric triangle extends the actual vertical line;
this is a consequence of the already proved genuine Klein betweenness. -/
lemma metric_extension_vertical (p q r : ℍ) (hp : p.re=0) (hq : q.re=0)
    (hpq : p≠q) (he : dist p q+dist q r=dist p r) : r.re=0 := by
  obtain ⟨α,β,_hα,_hβ,hsum,hpoint⟩ := metric_between_mem_klein_segment p r q he
  have hβ : β≠0 := by
    intro hz
    have hα : α=1 := by linarith
    apply hpq
    apply klein_injective
    simpa only [hz,hα,zero_smul,one_smul,add_zero] using hpoint
  apply (kleinVerticalForm_zero_iff 0 r).mp
  have hh := congrArg (kleinVerticalForm 0) hpoint
  rw [kleinVerticalForm_combo _ _ _ _ _ hsum,
    (kleinVerticalForm_zero_iff 0 p).mpr hp,
    (kleinVerticalForm_zero_iff 0 q).mpr hq] at hh
  simp only [mul_zero,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hβ

/-- Every literal whole hyperbolic isometric line has a real SL frame and
an actual signed affine arclength parameter; no periodic axis is assumed. -/
lemma exists_axis_frame_of_isometry (a : ℝ → ℍ) (ha : Isometry a) :
    ∃ (P : SL(2,ℝ)) (c : ℝ),
      (∀ t : ℝ,a t=conjugateAxis P (c+t)) ∨
      (∀ t : ℝ,a t=conjugateAxis P (c-t)) := by
  obtain ⟨S,hS0,hS1⟩ := canonical_exists_pair_vertical (a 0) (a 1)
  let b : ℝ → ℍ := fun t => S • a t
  have hb : Isometry b := (isometry_smul ℍ S).comp ha
  have hb0 : (b 0).re=0 := hS0
  have hb1 : (b 1).re=0 := hS1
  have h01 : b 0≠b 1 := fun h => zero_ne_one (hb.injective h)
  have hz (t : ℝ) : (b t).re=0 := by
    rcases le_or_gt t 0 with ht | ht
    · apply metric_extension_vertical (b 1) (b 0) (b t) hb1 hb0 h01.symm
      apply isometric_triangle_eq b hb 1 0 t
      rw [uIcc_of_ge (ht.trans (by norm_num : (0:ℝ)≤1))]
      exact ⟨ht,by norm_num⟩
    · rcases le_or_gt t 1 with ht1 | ht1
      · exact (vertical_metric_between (b 0) (b 1) (b t) hb0 hb1
          (isometric_triangle_eq b hb 0 t 1 (by
            rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]
            exact ⟨ht.le,ht1⟩))).1
      · apply metric_extension_vertical (b 0) (b 1) (b t) hb0 hb1 h01
        apply isometric_triangle_eq b hb 0 1 t
        rw [uIcc_of_le (by linarith : (0:ℝ)≤t)]
        exact ⟨by norm_num,ht1.le⟩
  let g : ℝ → ℝ := fun t => Real.log (b t).im
  have hgdist (s t : ℝ) : dist (g s) (g t)=dist s t :=
    (UpperHalfPlane.dist_of_re_eq ((hz s).trans (hz t).symm)).symm.trans (hb.dist_eq s t)
  have hsq0 (t : ℝ) : (g t-g 0)^2=t^2 := by
    have hh := congrArg (fun r : ℝ => r^2) (hgdist t 0)
    simpa only [Real.dist_eq,sub_zero,sq_abs] using hh
  have hsq1 (t : ℝ) : (g t-g 1)^2=(t-1)^2 := by
    have hh := congrArg (fun r : ℝ => r^2) (hgdist t 1)
    simpa only [Real.dist_eq,sq_abs] using hh
  have hcases : g 1=g 0+1 ∨ g 1=g 0-1 := by
    have hmul : (g 1-g 0-1)*(g 1-g 0+1)=0 := by nlinarith only [hsq0 1]
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hbaxis (t : ℝ) : b t=axis (g t) := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [axis_re] using hz t
    · simp only [axis_im,g,Real.exp_log (b t).im_pos]
  refine ⟨S⁻¹,g 0,?_⟩
  rcases hcases with hplus | hminus
  · left
    intro t
    have hgt : g t=g 0+t := by
      have h0 := hsq0 t
      have h1 := hsq1 t
      rw [hplus] at h1
      nlinarith only [h0,h1]
    apply (isometry_smul ℍ S).injective
    change b t=S • (S⁻¹ • axis (g 0+t))
    rw [smul_inv_smul,←hgt]
    exact hbaxis t
  · right
    intro t
    have hgt : g t=g 0-t := by
      have h0 := hsq0 t
      have h1 := hsq1 t
      rw [hminus] at h1
      nlinarith only [h0,h1]
    apply (isometry_smul ℍ S).injective
    change b t=S • (S⁻¹ • axis (g 0-t))
    rw [smul_inv_smul,←hgt]
    exact hbaxis t

lemma exists_frame_range (a : ℝ → ℍ) (ha : Isometry a) :
    ∃ P : SL(2,ℝ),range a=range (conjugateAxis P) := by
  obtain ⟨P,c,h | h⟩ := exists_axis_frame_of_isometry a ha
  · refine ⟨P,?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨c+t,(h t).symm⟩
    · rintro _ ⟨u,rfl⟩
      refine ⟨u-c,?_⟩
      rw [h]
      congr 1
      ring
  · refine ⟨P,?_⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨c-t,(h t).symm⟩
    · rintro _ ⟨u,rfl⟩
      refine ⟨c-u,?_⟩
      rw [h]
      congr 1
      ring

lemma metric_extension_mem_line (a : ℝ → ℍ) (ha : Isometry a)
    (s t : ℝ) (hst : s≠t) (r : ℍ)
    (he : dist (a s) (a t)+dist (a t) r=dist (a s) r) : r∈range a := by
  obtain ⟨P,hP⟩ := exists_frame_range a ha
  obtain ⟨u,hu⟩ := hP.subset (mem_range_self s)
  obtain ⟨v,hv⟩ := hP.subset (mem_range_self t)
  have hs : (P⁻¹ • a s).re=0 := by rw [←hu];simp only [conjugateAxis,inv_smul_smul,axis_re]
  have ht : (P⁻¹ • a t).re=0 := by rw [←hv];simp only [conjugateAxis,inv_smul_smul,axis_re]
  have hne : P⁻¹ • a s≠P⁻¹ • a t := by
    intro h
    exact hst (ha.injective ((isometry_smul ℍ P⁻¹).injective h))
  have hnorm : dist (P⁻¹ • a s) (P⁻¹ • a t)+dist (P⁻¹ • a t) (P⁻¹ • r)=
      dist (P⁻¹ • a s) (P⁻¹ • r) := by
    simpa only [(isometry_smul ℍ P⁻¹).dist_eq] using he
  have hr := metric_extension_vertical _ _ _ hs ht hne hnorm
  obtain ⟨w,hw⟩ := (Uniqueness.mem_range_axis_iff _).mpr hr
  apply hP.symm.subset
  refine ⟨w,?_⟩
  change P • axis w=r
  rw [hw,smul_inv_smul]


lemma smul_line_preserved_of_two_points (a : ℝ → ℍ) (ha : Isometry a)
    (g : SL(2,ℝ)) (s : ℝ) (hs : s≠0)
    (h0 : g • a 0∈range a) (hS : g • a s∈range a) :
    ∀ t : ℝ,g • a t∈range a := by
  obtain ⟨P,hP⟩ := exists_frame_range a ha
  obtain ⟨u,hu⟩ := hP.subset (mem_range_self 0)
  obtain ⟨v,hv⟩ := hP.subset (mem_range_self s)
  have huv : u≠v := by
    intro h
    have he : a 0=a s := hu.symm.trans ((congrArg (conjugateAxis P) h).trans hv)
    exact hs (ha.injective he).symm
  have hgu : conjugateAxis (g*P) u∈range (conjugateAxis P) := by
    have hh : g • conjugateAxis P u∈range (conjugateAxis P) := by
      rw [hu]
      exact hP.subset h0
    simpa only [conjugateAxis,mul_smul] using hh
  have hgv : conjugateAxis (g*P) v∈range (conjugateAxis P) := by
    have hh : g • conjugateAxis P v∈range (conjugateAxis P) := by
      rw [hv]
      exact hP.subset hS
    simpa only [conjugateAxis,mul_smul] using hh
  have hsub := geodesicLine_subset_of_two_points (g*P) P huv hgu hgv
  intro t
  obtain ⟨w,hw⟩ := hP.subset (mem_range_self t)
  apply hP.symm.subset
  apply hsub
  refine ⟨w,?_⟩
  simpa only [conjugateAxis,mul_smul] using congrArg (fun q : ℍ => g • q) hw

variable (Δ : Subgroup SL(2,ℝ)) [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) {k : ℕ} (z : Fin k → ℍ)

/-- The actual shortest separation cannot have a projected self-intersection
at two strictly internal parameters. Both possible relative deck-component
cases are proved; the equal-component case uses genuine H2 line rigidity. -/
lemma shortest_line_no_interior_repeat_of_translated_start_min
    (C D : selectedComponents Δ F z)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ)
    (hC : a 0∈componentClosure Δ F C.val) (hD : a ℓ∈componentClosure Δ F D.val)
    (hMinCD : ∀ x∈componentClosure Δ F C.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hMinTranslate : ∀ (δ : Δ) (E : selectedComponents Δ F z),
      E.val = translateComponent Δ F δ C.val → E ≠ D →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F D.val,ℓ≤dist x y)
    (hav : ∀ t∈Ioo 0 ℓ,∀ E : selectedComponents Δ F z,a t∉componentClosure Δ F E.val)
    (s t : ℝ) (hs0 : 0<s) (hst : s<t) (htℓ : t<ℓ)
    (he : OrbitSurface.projection Δ (a s)=OrbitSurface.projection Δ (a t)) : False := by
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ (a s) (a t)).mp he
  let E : selectedComponents Δ F z :=
    ⟨translateComponent Δ F δ C.val,selectedComponents_translate Δ F z C.val C.property δ⟩
  have hxE : δ • a 0∈componentClosure Δ F E.val := by
    rw [show E.val=translateComponent Δ F δ C.val from rfl,componentClosure_translate]
    exact ⟨a 0,hC,rfl⟩
  have hleft : dist (δ • a 0) (a t)=s := by
    calc
      _=dist (δ • a 0) (δ • a s) := by rw [hδ]
      _=dist (a 0) (a s) := (isometry_smul ℍ (δ:SL(2,ℝ))).dist_eq _ _
      _=s := by rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hs0]
  have hright : dist (a t) (a ℓ)=ℓ-t := by
    rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr htℓ)]
    ring
  have hshort : dist (δ • a 0) (a ℓ)≤ s +(ℓ-t) := by
    simpa only [hleft,hright] using dist_triangle (δ • a 0) (a t) (a ℓ)
  have hED : E=D := by
    by_contra hne
    have hm := hMinTranslate δ E rfl hne (δ • a 0) hxE (a ℓ) hD
    linarith
  have hxD : δ • a 0∈componentClosure Δ F D.val := by simpa only [hED] using hxE
  have hDom : componentClosure Δ F D.val=
      (fun x : ℍ => δ • x) '' componentClosure Δ F C.val := by
    rw [←hED]
    exact componentClosure_translate Δ F δ C.val
  obtain ⟨u,hu,huδ⟩ := hDom.subset hD
  have huδ' : δ • u=a ℓ := huδ
  have h0t : dist (a 0) (a t)=t := by
    rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos (hs0.trans hst)]
  have hupperLeft : dist (a 0) (δ • a 0)≤t+s := by
    have hh := dist_triangle (a 0) (a t) (δ • a 0)
    rw [h0t,dist_comm (a t) (δ • a 0),hleft] at hh
    exact hh
  have hminLeft := hMinCD (a 0) hC (δ • a 0) hxD
  have hU : dist u (a s)=ℓ-t := by
    calc
      _=dist (δ • u) (δ • a s) := ((isometry_smul ℍ (δ:SL(2,ℝ))).dist_eq _ _).symm
      _=dist (a ℓ) (a t) := by rw [huδ',hδ]
      _=ℓ-t := by rw [dist_comm,hright]
  have hS : dist (a s) (a ℓ)=ℓ-s := by
    rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr (hst.trans htℓ))]
    ring
  have hupperRight : dist u (a ℓ)≤(ℓ-t)+(ℓ-s) := by
    simpa only [hU,hS] using dist_triangle u (a s) (a ℓ)
  have hminRight := hMinCD u hu (a ℓ) hD
  have hsum : ℓ=t+s := by linarith
  have hdistLeft : dist (a 0) (δ • a 0)=ℓ := by linarith
  have htriangle : dist (a 0) (a t)+dist (a t) (δ • a 0)=dist (a 0) (δ • a 0) := by
    rw [h0t,dist_comm (a t) (δ • a 0),hleft,hdistLeft,hsum]
  have hR0 : δ • a 0∈range a :=
    metric_extension_mem_line a ha 0 t (ne_of_lt (hs0.trans hst)) _ htriangle
  have hRS : δ • a s∈range a := by rw [hδ];exact mem_range_self t
  have hpres := smul_line_preserved_of_two_points a ha δ s (ne_of_gt hs0) hR0 hRS
  obtain ⟨q,hq⟩ := shift_of_line_preserved Δ a ha δ hpres
  have hqt : s+q=t := ha.injective ((hq s).symm.trans hδ)
  have hδ0 : δ • a 0=a (t-s) := by
    calc
      δ • a 0=a (0+q) := hq 0
      _=a (t-s) := congrArg a (by linarith)
  exact hav (t-s) ⟨by linarith,by linarith⟩ D (hδ0 ▸ hxD)

lemma shortest_line_no_interior_repeat
    (C D : selectedComponents Δ F z) (hCD : C≠D)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ)
    (hC : a 0∈componentClosure Δ F C.val) (hD : a ℓ∈componentClosure Δ F D.val)
    (hmin : ∀ E H : selectedComponents Δ F z,E≠H →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y)
    (s t : ℝ) (hs0 : 0<s) (hst : s<t) (htℓ : t<ℓ)
    (he : OrbitSurface.projection Δ (a s)=OrbitSurface.projection Δ (a t)) : False := by
  exact shortest_line_no_interior_repeat_of_translated_start_min Δ F z C D a ha ℓ hC hD
    (hmin C D hCD) (fun _ E _ hne => hmin E D hne)
    (shortest_line_avoids_all_selected Δ F z C D hCD a ha ℓ (by linarith) hC hD hmin)
    s t hs0 hst htℓ he

lemma shortest_line_projected_interior_injective
    (C D : selectedComponents Δ F z) (hCD : C≠D)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ)
    (hC : a 0∈componentClosure Δ F C.val) (hD : a ℓ∈componentClosure Δ F D.val)
    (hmin : ∀ E H : selectedComponents Δ F z,E≠H →
      ∀ x∈componentClosure Δ F E.val,∀ y∈componentClosure Δ F H.val,ℓ≤dist x y) :
    InjOn (OrbitSurface.projection Δ ∘ a) (Ioo 0 ℓ) := by
  intro s hs t ht he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact shortest_line_no_interior_repeat Δ F z C D hCD a ha ℓ hC hD hmin s t hs.1 h ht.2 he
  · exact shortest_line_no_interior_repeat Δ F z C D hCD a ha ℓ hC hD hmin t s ht.1 h hs.2 he.symm

end WP.V5.Stage1.FirstExteriorArc
