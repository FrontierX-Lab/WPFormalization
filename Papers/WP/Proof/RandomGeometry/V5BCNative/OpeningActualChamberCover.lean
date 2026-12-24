import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualSideLocalFiniteness
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

/-! The genuine closed chambers in the common developed opening
have locally finite deck translates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening SideDevelopment
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut

theorem opening_physical_chamber_frontier_meets_side {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (d : ℝ) [Finite (OpeningFoldIndex t)] {z : ℍ}
    (hz : z ∈ frontier (openingPhysicalChamber D d)) :
    ∃ v s, z ∈ frontier (openingFoldExterior D d v s) := by
  by_contra! hNone
  let P := openingPhysicalChamber D d
  let U : Set ℍ := ⋂ p : OpeningFoldIndex t × Bool, (closure (openingFoldExterior D d p.1 p.2))ᶜ
  have hP : z ∈ P := by
    have hzC : z ∈ closure P := hz.1
    rwa [(isClosed_openingPhysicalChamber D d).closure_eq] at hzC
  have hzU : z ∈ U := by
    apply mem_iInter.mpr
    intro p hC
    have hE : z ∉ openingFoldExterior D d p.1 p.2 :=
      (mem_openingPhysicalChamber_iff D d z).mp hP p.1 p.2
    exact hNone p.1 p.2 ⟨hC,fun h => hE (interior_subset h)⟩
  have hU : IsOpen U := isOpen_iInter_of_finite (fun _ => isClosed_closure.isOpen_compl)
  have hUP : U ⊆ P := by
    intro w hw
    apply (mem_openingPhysicalChamber_iff D d w).mpr
    intro v s he
    exact (mem_iInter.mp hw (v,s)) (subset_closure he)
  exact hz.2 (interior_maximal hUP hU hzU)

private theorem hyperbolic_has_open_connected_subball (z : ℍ) :
    ∃ U : Set ℍ, IsOpen U ∧ IsPreconnected U ∧ z ∈ U ∧ U ⊆ ball z 1 := by
  have hEmb := klein_chart_openEmbedding
  have hOpen := hEmb.isOpenMap
  have hz : klein z ∈ klein '' ball z 1 := mem_image_of_mem _ (mem_ball_self zero_lt_one)
  obtain ⟨r,hr,hSub⟩ := Metric.isOpen_iff.mp (hOpen _ isOpen_ball) (klein z) hz
  let U := klein ⁻¹' ball (klein z) r
  have hU : IsOpen U := isOpen_ball.preimage continuous_klein
  have hRange : ball (klein z) r ⊆ range klein := hSub.trans (image_subset_range _ _)
  have hC : IsPreconnected U := (convex_ball (klein z) r).isPreconnected.preimage_of_isOpenMap
    klein_injective hOpen hRange
  refine ⟨U,hU,hC,mem_ball_self hr,?_⟩
  intro w hw
  obtain ⟨v,hv,he⟩ := hSub hw
  exact klein_injective he ▸ hv

private theorem opening_chamber_interiors_pairwise {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) :
    let l := openingFoldCoherentLift D d hd
    let P := openingPhysicalChamber D d
    Pairwise fun γ η : l.group =>
      Disjoint (interior ((fun z : ℍ => γ • z) '' P))
        (interior ((fun z : ℍ => η • z) '' P)) := by
  let Γ := openingFoldSurfaceGroup D d hd
  let l := openingFoldCoherentLift D d hd
  let P := openingPhysicalChamber D d
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hInt (γ : l.group) :
      (fun z : ℍ => γ • z) '' interior P = interior ((fun z : ℍ => γ • z) '' P) :=
    (Homeomorph.smul γ).image_interior P
  dsimp only
  intro γ η hNe
  rw [←hInt γ,←hInt η]
  refine disjoint_left.mpr ?_
  rintro x ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  change η • v = γ • u at he
  have hEq : OrbitSurface.projection l.group u = OrbitSurface.projection l.group v := by
    rw [←OrbitSurface.projection_smul l.group η v,he,OrbitSurface.projection_smul]
  have hP (i : OpeningFoldIndex t) (s : Bool) : Disjoint (interior P) (openingFoldExterior D d i s) :=
    disjoint_left.mpr (fun z hz => (mem_openingPhysicalChamber_iff D d z).mp (interior_subset hz) i s)
  have he' : u = v := opening_projection_eq_of_open_and_closed_chamber D hd Γ l rfl
    isOpen_interior hP hu ((mem_openingPhysicalChamber_iff D d v).mp (interior_subset hv)) hEq
  subst v
  have hFix : (η⁻¹*γ) • u = u := by
    rw [mul_smul,←he,inv_smul_smul]
  have hh := IsCancelSMul.eq_one_of_smul hFix
  have hMul := congrArg (fun x : l.group => η*x) hh
  exact hNe (by simpa only [mul_assoc,mul_inv_cancel_left,mul_one] using hMul)

/-- The entire closed physical chambers form a locally finite family
of actual translates. On a small connected ball, a chamber is detected
by a side crossing or by the unique interior tile at its center. -/
theorem actual_opening_physical_chambers_locallyFinite
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) '' openingPhysicalChamber D d) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let P := openingPhysicalChamber D d
  let A (γ : l.group) := (fun z : ℍ => γ • z) '' P
  let := R.verticesFinite
  let : Finite (OpeningFoldIndex t.val) := Finite.of_injective Subtype.val Subtype.val_injective
  let J := OpeningFoldIndex t.val × Bool
  dsimp only
  intro z
  obtain ⟨U,hU,hUC,hzU,hSub⟩ := hyperbolic_has_open_connected_subball z
  let K := closedBall z 1
  have hK : IsCompact K := isCompact_closedBall z 1
  let B (i : J) : Set l.group :=
    {γ | (((fun z : ℍ => γ • z) '' frontier (openingFoldExterior D d i.1 i.2)) ∩ K).Nonempty}
  let T : Set l.group := ⋃ i, B i
  have hT : T.Finite := Set.finite_iUnion (fun i =>
    (actual_opening_fold_sides_locallyFinite t R hd i.1 i.2).finite_nonempty_inter_compact hK)
  let S : Set l.group := {γ | z ∈ interior (A γ)}
  have hS : S.Subsingleton := by
    intro γ hγ η hη
    by_contra hne
    exact disjoint_left.mp (opening_chamber_interiors_pairwise D hd.le hne) hγ hη
  refine ⟨U,hU.mem_nhds hzU,(hT.union hS.finite).subset ?_⟩
  intro γ hγ
  by_cases hCross : (frontier (A γ) ∩ U).Nonempty
  · left
    obtain ⟨x,hxF,hxU⟩ := hCross
    have hFr : (fun w : ℍ => γ • w) '' frontier P = frontier (A γ) :=
      (Homeomorph.smul γ).image_frontier P
    rw [←hFr] at hxF
    obtain ⟨w,hw,rfl⟩ := hxF
    obtain ⟨v,s,hSide⟩ := opening_physical_chamber_frontier_meets_side D d hw
    exact mem_iUnion.mpr ⟨(v,s),γ • w,mem_image_of_mem _ hSide,
      mem_closedBall.mpr (mem_ball.mp (hSub hxU)).le⟩
  right
  have hA : IsClosed (A γ) := (Homeomorph.smul γ).isClosedMap _ (isClosed_openingPhysicalChamber D d)
  have hCover : U ⊆ interior (A γ) ∪ (A γ)ᶜ := by
    intro w hw
    by_cases hIn : w ∈ A γ
    · exact Or.inl ((mem_interior_iff_notMem_frontier hIn).mpr (fun hFw => hCross ⟨w,hFw,hw⟩))
    · exact Or.inr hIn
  obtain ⟨w,hwA,hwU⟩ := hγ
  have hwI : w ∈ interior (A γ) :=
    (mem_interior_iff_notMem_frontier hwA).mpr (fun hFw => hCross ⟨w,hFw,hwU⟩)
  have hDis : Disjoint (interior (A γ)) (A γ)ᶜ :=
    disjoint_left.mpr (fun _ hi hn => hn (interior_subset hi))
  exact (hUC.subset_left_of_subset_union isOpen_interior hA.isOpen_compl hDis hCover ⟨w,hwU,hwI⟩) hzU


private theorem opening_fold_exterior_klein_affine {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) (v : OpeningFoldIndex t) (s : Bool) :
    ∃ f : ℂ → ℝ, Continuous f ∧
      (∀ (x y : ℂ) (a b : ℝ), a+b=1 → f (a • x+b • y) = a*f x+b*f y) ∧
      ∀ z : ℍ, z ∈ openingFoldExterior D d v s ↔ f (klein z) < 0 := by
  by_cases hv : v.val = rootVertex _
  · cases s
    · let r := 1/(2*d)
      refine ⟨kleinCircleForm (-r) r,?_,kleinCircleForm_combo _ _,?_⟩
      · unfold kleinCircleForm
        fun_prop
      · intro z
        rw [openingFoldExterior,ite_eq_left hv]
        change d*(z.re^2+z.im^2)+z.re < 0 ↔ kleinCircleForm (-r) r (klein z) < 0
        have h := not_congr (kleinCircleForm_nonneg_iff (-r) r z)
        simp only [not_le] at h
        rw [h]
        have he : d*((z.re-(-r))^2+z.im^2-r^2) = d*(z.re^2+z.im^2)+z.re := by
          dsimp only [r]
          field_simp [hd.ne']
          ring
        rw [←he]
        constructor
        · intro hNeg
          by_contra! hNon
          exact (not_lt_of_ge (mul_nonneg hd.le (sub_nonneg.mpr hNon))) hNeg
        · exact fun hNeg => mul_neg_of_pos_of_neg hd (sub_neg.mpr hNeg)
    · refine ⟨fun z => -kleinVerticalForm 1 z,?_,?_,?_⟩
      · unfold kleinVerticalForm
        fun_prop
      · intro x y a b hab
        change -kleinVerticalForm 1 (a • x+b • y) = a*(-kleinVerticalForm 1 x)+b*(-kleinVerticalForm 1 y)
        rw [kleinVerticalForm_combo _ _ _ _ _ hab]
        ring
      · intro z
        rw [openingFoldExterior,ite_eq_left hv]
        change 1 < z.re ↔ -kleinVerticalForm 1 (klein z) < 0
        rw [neg_neg_iff_pos,kleinVerticalForm_pos_iff]
  · let j : Fin 3 := if s then 1 else 2
    obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (D.chart v.val*sideFrame j)
    refine ⟨boundaryAxisAffine P,(boundaryAxisAffine P).continuous,?_,?_⟩
    · intro x y a b hab
      let g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹
      simp only [boundaryAxisAffine_numerator,kleinActionNumer,Complex.add_re,Complex.smul_re,
        Complex.add_im,Complex.smul_im,smul_eq_mul]
      change _ = _
      linear_combination -(2*g 0 0*g 1 0+2*g 0 1*g 1 1)*hab
    · intro z
      rw [boundaryAffine_neg_iff,←mk_smul,QuotientGroup.mk_inv,hP,mul_inv_rev,mul_smul,
        openingFoldExterior,ite_eq_right hv]
      constructor
      · rintro ⟨u,hu,rfl⟩
        rwa [inv_smul_smul]
      · intro hz
        exact ⟨(D.chart v.val)⁻¹ • z,hz,smul_inv_smul _ _⟩

private theorem opening_fold_exterior_nonempty {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (s : Bool) : (openingFoldExterior D d v s).Nonempty := by
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv]
    cases s
    · let w := openingRailPoint 0 1 one_pos
      refine ⟨(openingMatrix d)⁻¹ • w,?_⟩
      change d*(((openingMatrix d)⁻¹ • w).re^2+((openingMatrix d)⁻¹ • w).im^2)+
        ((openingMatrix d)⁻¹ • w).re < 0
      apply (opening_matrix_strict_left_side d _).mp
      rw [smul_inv_smul]
      exact zero_lt_one
    · refine ⟨openingRailPoint 2 1 one_pos,?_⟩
      change (1:ℝ) < 2
      norm_num
  · rw [openingFoldExterior,ite_eq_right hv]
    let j : Fin 3 := if s then 1 else 2
    let w := openingRailPoint (-1) 1 one_pos
    refine ⟨D.chart v.val • (sideFrame j • w),⟨sideFrame j • w,?_,rfl⟩⟩
    change ((sideFrame j)⁻¹ • (sideFrame j • w)).re < 0
    rw [inv_smul_smul]
    exact neg_lt_zero.mpr zero_lt_one

private theorem positive_parameter_in_open_set {U : Set ℂ} (hU : IsOpen U) {f : ℝ → ℂ}
    (hf : Continuous f) (h₀ : f 0 ∈ U) : ∃ r : ℝ, 0 < r ∧ f r ∈ U := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0 h₀
  refine ⟨r/2,half_pos hr,h ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
  linarith only [hr]

private theorem affine_side_strictly_positive_in_open_complement {U E : Set ℍ}
    (hU : IsOpen U) (hSep : Disjoint U E) (hE : E.Nonempty) (f : ℂ → ℝ)
    (hComb : ∀ (x y : ℂ) (a b : ℝ), a+b=1 → f (a • x+b • y) = a*f x+b*f y)
    (hEf : ∀ z : ℍ, z ∈ E ↔ f (klein z) < 0) (o : ℍ) (ho : o ∈ U) :
    0 < f (klein o) := by
  have hNon : 0 ≤ f (klein o) := le_of_not_gt fun h => disjoint_left.mp hSep ho ((hEf _).mpr h)
  by_contra! hZero
  have hf₀ : f (klein o) = 0 := hZero.antisymm hNon
  obtain ⟨z,hz⟩ := hE
  let F (r : ℝ) := (1-r) • klein o+r • klein z
  have hC : Continuous F := by fun_prop
  have hOpen : IsOpen (klein '' U) := klein_chart_openEmbedding.isOpenMap U hU
  have hF₀ : F 0 ∈ klein '' U := by
    simpa [F] using (mem_image_of_mem klein ho)
  obtain ⟨r,hr,w,hw,he⟩ := positive_parameter_in_open_set hOpen hC hF₀
  have hNeg : f (F r) < 0 := by
    dsimp only [F]
    rw [hComb _ _ _ _ (by ring),hf₀,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg hr ((hEf _).mp hz)
  exact disjoint_left.mp hSep hw ((hEf _).mpr (by simpa only [he] using hNeg))

/-- The original geometric exterior closures are mutually disjoint
inside the upper half-plane. In the actual open Klein disk a shared
point would allow a small extension of the line from the chamber
interior into both strict exteriors. -/
theorem pairwise_disjoint_opening_fold_exterior_closures {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) :
    Pairwise fun i j : OpeningFoldIndex t × Bool =>
      Disjoint (closure (openingFoldExterior D d i.1 i.2)) (closure (openingFoldExterior D d j.1 j.2)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hzI hzJ
  let o := openingRailPoint (1/2) 1 one_pos
  have ho : o ∈ openingFoldBaseRegion := by
    change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1 ∧ (1/2:ℝ)<(1/2)^2+1^2
    norm_num
  obtain ⟨f,hf,hfC,hEf⟩ := opening_fold_exterior_klein_affine D hd i.1 i.2
  obtain ⟨g,hg,hgC,hEg⟩ := opening_fold_exterior_klein_affine D hd j.1 j.2
  have hOf : 0 < f (klein o) := affine_side_strictly_positive_in_open_complement
    isOpen_openingFoldBaseRegion (opening_fold_base_disjoint_exterior D hd.le i.1 i.2)
    (opening_fold_exterior_nonempty D d i.1 i.2) f hfC hEf o ho
  have hOg : 0 < g (klein o) := affine_side_strictly_positive_in_open_complement
    isOpen_openingFoldBaseRegion (opening_fold_base_disjoint_exterior D hd.le j.1 j.2)
    (opening_fold_exterior_nonempty D d j.1 j.2) g hgC hEg o ho
  have hzf : f (klein z) ≤ 0 :=
    closure_minimal (fun x hx => ((hEf x).mp hx).le)
      (isClosed_le (hf.comp continuous_klein) continuous_const) hzI
  have hzg : g (klein z) ≤ 0 :=
    closure_minimal (fun x hx => ((hEg x).mp hx).le)
      (isClosed_le (hg.comp continuous_klein) continuous_const) hzJ
  let F (r : ℝ) := (1+r) • klein z+(-r) • klein o
  have hF : Continuous F := by fun_prop
  have hOpen : IsOpen (klein '' (univ : Set ℍ)) := klein_chart_openEmbedding.isOpenMap _ isOpen_univ
  have hF₀ : F 0 ∈ klein '' (univ : Set ℍ) := by
    simp [F]
  obtain ⟨r,hr,w,_,he⟩ := positive_parameter_in_open_set hOpen hF hF₀
  have hFneg : f (klein w) < 0 := by
    rw [he]
    dsimp only [F]
    rw [hfC _ _ _ _ (by ring)]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hzf)
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hOf)
  have hGneg : g (klein w) < 0 := by
    rw [he]
    dsimp only [F]
    rw [hgC _ _ _ _ (by ring)]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hzg)
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hOg)
  exact disjoint_left.mp (pairwise_openingFoldExterior D hd.le hij) ((hEf _).mpr hFneg) ((hEg _).mpr hGneg)


private theorem opening_fold_letter_actual_lift {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 ≤ d) (v : OpeningFoldIndex t) (s : Bool) :
    let l := openingFoldCoherentLift D d hd
    ∃ γ : l.group, ∀ z : ℍ, γ • z = openingFoldLetter D d (v,s) • z := by
  let Γ := openingFoldSurfaceGroup D d hd
  let l := openingFoldCoherentLift D d hd
  have hG : openingFoldGenerator D d v ∈ Γ.val.group := by
    change openingFoldGenerator D d v ∈ (openingFoldHom D d).range
    exact ⟨FreeGroup.of v,FreeGroup.lift_apply_of⟩
  have hL : openingFoldLetter D d (v,s) ∈ Γ.val.group := by
    cases s
    · exact Γ.val.group.inv_mem hG
    · exact hG
  let γ : Deck Γ := ⟨openingFoldLetter D d (v,s),hL⟩
  refine ⟨l.equivalence.symm γ,fun z => ?_⟩
  change ((l.equivalence.symm γ : l.group):SL(2,ℝ)) • z = _
  rw [←mk_smul,l.projects,MulEquiv.apply_symm_apply]

private theorem opening_physical_chamber_covers_near_mem {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) [Finite (OpeningFoldIndex t)] (z : ℍ)
    (hz : z ∈ openingPhysicalChamber D d) :
    let l := openingFoldCoherentLift D d hd.le
    ∃ U : Set ℍ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, ∃ γ : l.group, γ • w ∈ openingPhysicalChamber D d := by
  let l := openingFoldCoherentLift D d hd.le
  let P := openingPhysicalChamber D d
  by_cases hzInt : z ∈ interior P
  · exact ⟨interior P,isOpen_interior,hzInt,fun w hw => ⟨1,by
      rw [one_smul]
      exact interior_subset hw⟩⟩
  have hzF : z ∈ frontier P := ⟨subset_closure hz,hzInt⟩
  obtain ⟨v,s,hSide⟩ := opening_physical_chamber_frontier_meets_side D d hzF
  let J := OpeningFoldIndex t × Bool
  let E (i : J) := openingFoldExterior D d i.1 i.2
  let N (p : J) : Set ℍ := ⋂ i : {i : J // i ≠ p}, (closure (E i.val))ᶜ
  let L := openingFoldLetter D d (v,!s)
  have hN (p : J) : IsOpen (N p) := isOpen_iInter_of_finite (fun _ => isClosed_closure.isOpen_compl)
  have hNmem (p : J) {w : ℍ} (hw : w ∈ closure (E p)) : w ∈ N p := by
    apply mem_iInter.mpr
    intro i hi
    exact disjoint_left.mp (pairwise_disjoint_opening_fold_exterior_closures D hd i.property) hi hw
  have hOther : L • z ∈ closure (E (v,!s)) := by
    by_contra h
    have he := (opening_fold_exterior_pairing_mem_complement D d v (!s) (L • z)).mpr h
    have hBack : openingFoldLetter D d (v,!!s) • (L • z) = z := by
      rw [opening_fold_letter_opposite_inverse D d v (!s)]
      exact inv_smul_smul L z
    rw [hBack,Bool.not_not] at he
    exact ((mem_openingPhysicalChamber_iff D d z).mp hz v s) he
  let U := N (v,s) ∩ (fun w : ℍ => L • w) ⁻¹' N (v,!s)
  have hU : IsOpen U := (hN _).inter ((hN _).preimage (continuous_const_smul L))
  refine ⟨U,hU,⟨hNmem _ hSide.1,hNmem _ hOther⟩,?_⟩
  intro w hw
  by_cases hExt : w ∈ E (v,s)
  · obtain ⟨γ,hγ⟩ := opening_fold_letter_actual_lift D hd.le v (!s)
    refine ⟨γ,?_⟩
    rw [hγ w]
    apply (mem_openingPhysicalChamber_iff D d (L • w)).mpr
    intro v' s' hs'
    by_cases he : (v',s') = (v,!s)
    · have hs : L • w ∈ E (v,!s) := he ▸ hs'
      exact ((opening_fold_exterior_pairing_mem_complement D d v s w).mp hs)
        (subset_closure hExt)
    · exact (mem_iInter.mp hw.2 ⟨(v',s'),he⟩) (subset_closure hs')
  · refine ⟨1,?_⟩
    rw [one_smul]
    apply (mem_openingPhysicalChamber_iff D d w).mpr
    intro v' s' hE
    by_cases he : (v',s') = (v,s)
    · exact hExt (he ▸ hE)
    · exact (mem_iInter.mp hw.1 ⟨(v',s'),he⟩) (subset_closure hE)

/-- The actual signed fold chambers cover the entire opened upper
half-plane. This is the literal positive degree-one side domain on
the same group as the old pieces, the retained wedge, and the waist. -/
theorem actual_opening_physical_chambers_cover
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    (⋃ γ : l.group, (fun z : ℍ => γ • z) '' openingPhysicalChamber D d) = univ := by
  let D := R.geometry.atlas
  let l := openingFoldCoherentLift D d hd.le
  let P := openingPhysicalChamber D d
  let A : Set ℍ := ⋃ γ : l.group, (fun z : ℍ => γ • z) '' P
  let := R.verticesFinite
  let : Finite (OpeningFoldIndex t.val) := Finite.of_injective Subtype.val Subtype.val_injective
  have hClosed : IsClosed A := (actual_opening_physical_chambers_locallyFinite t R hd).isClosed_iUnion
    (fun γ => (Homeomorph.smul γ).isClosedMap _ (isClosed_openingPhysicalChamber D d))
  have hOpen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨η,z,hz,rfl⟩ := mem_iUnion.mp hy
    obtain ⟨U,hU,hzU,hNear⟩ := opening_physical_chamber_covers_near_mem D hd z hz
    have hMap : IsOpen ((fun w : ℍ => η • w) '' U) := (Homeomorph.smul η).isOpenMap U hU
    apply Filter.mem_of_superset (hMap.mem_nhds (mem_image_of_mem _ hzU))
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨γ,hγ⟩ := hNear w hw
    apply mem_iUnion.mpr
    refine ⟨η*γ⁻¹,γ • w,hγ,?_⟩
    simp only [mul_smul,inv_smul_smul]
  let o := openingRailPoint (1/2) 1 one_pos
  have ho : o ∈ openingFoldBaseRegion := by
    change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1 ∧ (1/2:ℝ)<(1/2)^2+1^2
    norm_num
  have hoP : o ∈ P := (mem_openingPhysicalChamber_iff D d o).mpr (fun i s =>
    disjoint_left.mp (opening_fold_base_disjoint_exterior D hd.le i s) ho)
  have hoA : o ∈ A := mem_iUnion.mpr ⟨1,o,hoP,one_smul _ _⟩
  have hDis : Disjoint A Aᶜ := disjoint_compl_right
  have hC : IsPreconnected (univ : Set ℍ) := by
    let W := Metric.ball (0:ℂ) 1
    have hPre := (convex_ball (0:ℂ) 1).isPreconnected.preimage_of_isOpenMap klein_injective
      klein_chart_openEmbedding.isOpenMap (show W ⊆ range klein from fun w hw =>
        ⟨kleinHomeomorph.symm ⟨w,hw⟩,congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w,hw⟩)⟩)
    have he : klein ⁻¹' W = (univ : Set ℍ) := by
      ext w
      simpa [W] using klein_norm_lt_one w
    exact he ▸ hPre
  have hSub : (univ : Set ℍ) ⊆ A := hC.subset_left_of_subset_union hOpen hClosed.isOpen_compl hDis
    (by rw [union_compl_self]) ⟨o,mem_univ _,hoA⟩
  exact subset_antisymm (subset_univ _) hSub


private theorem opening_fold_letter_from_closed_chamber {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (d : ℝ) (p : OpeningFoldIndex t × Bool) {z : ℍ}
    (hz : z ∈ openingPhysicalChamber D d) :
    openingFoldLetter D d p • z ∈ closure (openingFoldExterior D d p.1 p.2) := by
  by_contra hNo
  have he := (opening_fold_exterior_pairing_mem_complement D d p.1 p.2
    (openingFoldLetter D d p • z)).mpr hNo
  have hBack := opening_fold_letter_opposite_inverse D d p.1 p.2
  rw [hBack,inv_smul_smul] at he
  exact ((mem_openingPhysicalChamber_iff D d z).mp hz p.1 (!p.2)) he

private theorem opening_reduced_word_from_closed_chamber {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) (p : OpeningFoldIndex t × Bool)
    (w : List (OpeningFoldIndex t × Bool)) (hReduced : FreeGroup.IsReduced (p::w)) {z : ℍ}
    (hz : z ∈ openingPhysicalChamber D d) :
    let u := openingFoldWord D d (p::w) • z
    u ∈ closure (openingFoldExterior D d p.1 p.2) ∧
      (w ≠ [] → u ∈ openingFoldExterior D d p.1 p.2) := by
  induction w generalizing p with
  | nil =>
    change _ ∧ _
    simp only [openingFoldWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact ⟨opening_fold_letter_from_closed_chamber D d p hz,fun h => (h rfl).elim⟩
  | cons q w ih =>
    obtain ⟨hPQ,hTail⟩ := FreeGroup.isReduced_cons_cons.mp hReduced
    let u := openingFoldWord D d (q::w) • z
    have hu := (ih q hTail).1
    have hNe : q ≠ (p.1,!p.2) := by
      intro hEq
      have hSame : p.1 = q.1 := (congrArg Prod.fst hEq).symm
      have hs := (hPQ hSame).trans (congrArg Prod.snd hEq)
      cases hp : p.2 <;> simp [hp] at hs
    have hU : u ∉ closure (openingFoldExterior D d p.1 (!p.2)) :=
      disjoint_left.mp (pairwise_disjoint_opening_fold_exterior_closures D hd hNe) hu
    have hMove := (opening_fold_exterior_pairing_mem_complement D d p.1 (!p.2) u).mpr hU
    rw [Bool.not_not] at hMove
    have hWord : openingFoldWord D d (p::q::w) • z ∈ openingFoldExterior D d p.1 p.2 := by
      change (openingFoldLetter D d p * openingFoldWord D d (q::w)) • z ∈ _
      rw [mul_smul]
      exact hMove
    exact ⟨subset_closure hWord,fun _ => hWord⟩

/-- In the actual closed positive chamber, two representatives of
the same point coincide or are related by their single physical
paired side. No longer reduced word can identify representatives in
the chamber. -/
theorem actual_opening_closed_chamber_representatives_eq_or_paired {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    {z w : ℍ} (hz : z ∈ openingPhysicalChamber D d) (hw : w ∈ openingPhysicalChamber D d)
    (hEq : OrbitSurface.projection (openingFoldCoherentLift D d hd.le).group z =
      OrbitSurface.projection (openingFoldCoherentLift D d hd.le).group w) :
    z = w ∨ ∃ v s, z ∈ frontier (openingFoldExterior D d v (!s)) ∧
      w = openingFoldLetter D d (v,s) • z := by
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group z w).mp hEq
  have hDeck := (l.equivalence g).property
  change (l.equivalence g : PSL2) ∈ (openingFoldHom D d).range at hDeck
  obtain ⟨a,ha⟩ := hDeck
  have hMove : openingFoldHom D d a • z = w := by
    rw [ha,←l.projects g,mk_smul]
    exact hg
  rw [openingFoldHom_toWord] at hMove
  have hRed := FreeGroup.isReduced_toWord (x:=a)
  cases he : a.toWord with
  | nil =>
    left
    simpa [he,openingFoldWord] using hMove
  | cons p tail =>
    rw [he] at hRed hMove
    have h := opening_reduced_word_from_closed_chamber D hd p tail hRed hz
    have ht : tail = [] := by
      by_contra! hNot
      have hh := h.2 hNot
      change openingFoldWord D d (p::tail) • z ∈ _ at hh
      rw [hMove] at hh
      exact ((mem_openingPhysicalChamber_iff D d w).mp hw p.1 p.2) hh
    subst tail
    have hew : openingFoldLetter D d p • z = w := by simpa [openingFoldWord] using hMove
    have hzCl : z ∈ closure (openingFoldExterior D d p.1 (!p.2)) := by
      by_contra hClosed
      have hOther := (opening_fold_exterior_pairing_mem_complement D d p.1 (!p.2) z).mpr hClosed
      rw [Bool.not_not,hew] at hOther
      exact ((mem_openingPhysicalChamber_iff D d w).mp hw p.1 p.2) hOther
    exact Or.inr ⟨p.1,p.2,⟨hzCl,fun h => ((mem_openingPhysicalChamber_iff D d z).mp hz p.1 (!p.2))
      (interior_subset h)⟩,hew.symm⟩

end WP.V5.Brownian.BC.OpeningHead
