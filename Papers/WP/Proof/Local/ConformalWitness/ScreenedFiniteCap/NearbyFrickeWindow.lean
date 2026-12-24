import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NearbyFrickeProbes
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ProbeAxisAttachment
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeWindowCorrespondence

/-! A screened nearby cap in the real holonomy window is the same
original bounded cap in the ambient surface. Its probe need not be
the ambient root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.Local.WindowGroup WP.V5.Stage1 WP.V5.Local.FullWordCut WP.V5.Local.Factorial
open WP.V5.Local.Joint WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

private theorem separates_probe_SL (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hSep : waistSeparates p) :
    ∃ y : SLOrbit l.group, y ∉ slProjection l.group '' axisSet p.val.1.2 ∧
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y := by
  obtain ⟨z,hz,hn⟩ := hSep
  have hOff : slProjection l.group z ∉ slProjection l.group '' axisSet p.val.1.2 := by
    rintro ⟨w,hw,he⟩
    obtain ⟨b,hb⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group w z).mp he
    exact hz (mem_iUnion.mpr ⟨l.equivalence b,w,hw,
      (CoherentLift.lift_action (Deck p.val.1.1) l b w).trans hb⟩)
  refine ⟨slProjection l.group z,hOff,fun he => hn ?_⟩
  apply (sameWaistSide_iff_original_component p.val.1.1 l p.val.1.2 p.property.1
    p.property.2.1 p.val.2 z).mpr
  rw [he]
  exact mem_connectedComponentIn hOff

/-- The literal near-waist radius is enough to extend a screened
cap read from the full window to the original ambient surface. -/
theorem nearby_fricke_screened_waist_extends
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (k : ℕ) (d L t R₁ D ε : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : ε ≤ 1/4)
    (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (a : PSL2)
    (hNear : nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε
      (fullWindowSurface Γ (retainedCapWindow (R₁+D) L)) a) :
    nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Γ a := by
  let N := retainedCapWindow (R₁+D) L
  let K := fullWindowSurface Γ N
  obtain ⟨p,hPair,hScreen,u,⟨huA,huR⟩,huX⟩ := hNear
  have hpK : p.val.1.1 = K := congrArg Prod.fst hPair
  have hpA : p.val.1.2 = a := congrArg Prod.snd hPair
  have hSub : p.val.1.1.val.group ≤ Γ.val.group := hpK ▸ fullWindowSurface_le Γ N
  have hWin : actualFullWindow p.val.1.1 N = actualFullWindow Γ N := by
    rw [hpK]
    exact fullWindowSurface_window_eq Γ N
  let lK := CoherentLift.restrictLift l p.val.1.1.val.group hSub
  have hBoundP := hBound p hScreen
  obtain ⟨hp,hs,hSep,hLen,hC,hArea,hFr,hDeep⟩ := hScreen
  have huA' : u ∈ axisSet p.val.1.2 := hpA.symm ▸ huA
  have huD : dist UpperHalfPlane.I u ≤ R₁ := by
    simpa only [mem_closedBall,dist_comm] using huR
  have hxD : dist UpperHalfPlane.I p.val.2 ≤ R₁+1/4 :=
    (dist_triangle _ u _).trans (by linarith only [huD,huX,hε])
  have hLengthPos : 0 < pslWaistLength p.val.1.2 := by
    obtain ⟨f,hf,P,hP,hF⟩ := p.property.2.1
    rwa [pslWaistLength_eq_period _ f hf P hP hF]
  have hWidth' : ε ≤ Real.arsinh (1/Real.sinh (pslWaistLength p.val.1.2/2)) := by
    apply hWidth.trans
    apply Real.arsinh_le_arsinh.mpr
    apply one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (half_pos hLengthPos))
    exact Real.sinh_le_sinh.mpr (by linarith only [hLen.2])
  have hAttach := axis_attached_to_side_of_standard_collar_probe p lK hp hs
    ((infDist_le_dist_of_mem huA').trans_lt ((dist_comm u p.val.2 ▸ huX).trans_le hWidth')) huA'
  obtain ⟨f,hf,P,hP,hF⟩ := p.property.2.1
  have hP' : P ≤ L := (pslWaistLength_eq_period _ f hf P hP hF).symm.trans_le hLen.2
  rw [axisSet_eq_range _ f hf P hP hF] at huA'
  obtain ⟨s,rfl⟩ := huA'
  have hN : 2 * (R₁+D+L) + 2 ≤ N := by
    have h := le_retainedCapWindow (R₁+D) L
    linarith only [h]
  obtain ⟨q,hq,hqP,hqS,hSide,hGroup,_⟩ :=
    waistLiftSide_extends_of_preserved_fullWindow Γ l p hSub N hWin hs hp
      R₁ (R₁+1/4) D (1/4) t (by norm_num) ht hDeep f hf P hP hF s huD hxD
      (by linarith only [hN,hP',hD])
      (by linarith only [hN,hP',hD,hL])
      (by linarith only [hN,hxD,hD,hL])
      (by linarith only [hN,hxD,hD,hL]) hBoundP
  have hComp : waistLiftSide p =
      connectedComponentIn (translatedAxis Γ p.val.1.2)ᶜ p.val.2 := by
    rw [← hSide]
    change connectedComponentIn (translatedAxis q.val.1.1 q.val.1.2)ᶜ q.val.2 = _
    rw [hq]
  have hpΓ : IsPrimitiveIn Γ.val.group p.val.1.2 := by rwa [hq] at hqP
  have hsΓ : hasSimpleWaistTrace Γ p.val.1.2 := by rwa [hq] at hqS
  obtain ⟨y,hy,hSL⟩ := separates_probe_SL p lK hSep
  let δ := min (1/4 : ℝ) (Real.log 2)
  have hδ : 0 < δ := lt_min (by norm_num) (Real.log_pos (by norm_num))
  have hδ' : δ ≤ 1/4 := min_le_left _ _
  have hU : f s ∈ translatedAxis Γ p.val.1.2 :=
    mem_iUnion.mpr ⟨1,f s,by rw [axisSet_eq_range _ f hf P hP hF]; exact mem_range_self s,
      by simp only [Subgroup.coe_one,one_smul]⟩
  have hOther := screened_cap_separates_in_ambient p Γ hSub l lK hp hpΓ hs hsΓ hComp
    y hy hSL N hWin D (1/4) t δ (by norm_num) ht hδ (min_le_right _ _) (f s)
    hAttach hU (by linarith only [hN,huD,hδ',hxD,hD,hL]) hBoundP
  have hqΓ : q.val.1.1 = Γ := congrArg (fun p => p.1.1) hq
  let lQ : SL2Lift (Deck q.val.1.1) := hqΓ.symm ▸ l
  have hSepQ : waistSeparates q := (waistSeparates_iff_actual_other_component q lQ).mpr (by
    rw [hq]
    exact hOther)
  have hLenQ : pslWaistLength q.val.1.2 ∈ Icc d L := by rwa [hq]
  have hAreaQ : waistOpenSideArea q.val.1.1 q.val.1.2 q.val.2 ≠ ⊤ := by
    rw [waistOpenSideArea_eq_of_shared_side q p lQ lK hSide hGroup]
    exact hArea
  have hxQ : q.val.2 = p.val.2 := by
    have h := congrArg (fun v : (SurfaceGroup × PSL2) × ℍ => v.2) hq
    exact h
  have hDepthQ : ¬waistSideDeepCusp q t := by
    change ¬groupDeepCusp (waistSideGroup q) q.val.2 t
    rw [hGroup,hxQ]
    exact hDeep
  have hQPrim : IsPrimitiveIn q.val.1.1.val.group q.val.1.2 := by rwa [hqΓ]
  have hQSimple : hasSimpleWaistTrace q.val.1.1 q.val.1.2 := by rwa [hqΓ]
  refine ⟨q,?_,⟨hQPrim,hQSimple,hSepQ,hLenQ,hGroup.symm ▸ hC,hAreaQ,hGroup.symm ▸ hFr,hDepthQ⟩,
    f s,⟨huA,huR⟩,?_⟩
  · rw [hq,hpA]
  · rwa [hq]

private theorem near_translated_axis_eq_of_cuspConjugate (Γ : SurfaceGroup) (a b : PSL2)
    (h : cuspConjugate Γ a b) : translatedAxis Γ a = translatedAxis Γ b := by
  obtain ⟨d,hd,hD⟩ := h
  let e : Deck Γ := ⟨d,hd⟩
  have hA : axisSet b = (fun z : ℍ => d • z) '' axisSet a := by
    rcases hD with hD | hD
    · rw [hD,axisSet_conjugate]
    · rw [hD,axisSet_conjugate,axisSet_inv]
  ext z
  constructor
  · intro h
    obtain ⟨g,v,hv,rfl⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨g*e⁻¹,d • v,?_,?_⟩
    · rw [hA]
      exact mem_image_of_mem _ hv
    · change ((g : PSL2)*d⁻¹) • (d • v) = (g : PSL2) • v
      rw [mul_smul,inv_smul_smul]
  · intro h
    obtain ⟨g,v,hv,rfl⟩ := mem_iUnion.mp h
    obtain ⟨w,hw,rfl⟩ := hA ▸ hv
    exact mem_iUnion.mpr ⟨g*e,w,hw,by change ((g : PSL2)*d) • w = _; rw [mul_smul]⟩

/-- Every actual nearby screened cap is already recognized by the full
window at the paper's radius. The designated near waist and the actual
probe are kept, even if the recovered side uses another representative. -/
theorem nearby_fricke_screened_waist_reconstructs
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (k : ℕ) (d L t R₁ D ε : ℝ) (hD : 0 ≤ D) (hL : 0 < L)
    (ht : 0 ≤ t) (hε : ε ≤ 1/4)
    (hWidth : ε ≤ Real.arsinh (1/Real.sinh (L/2)))
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D)
    (a : PSL2) (hNear : nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε Γ a) :
    nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε
      (fullWindowSurface Γ (retainedCapWindow (R₁+D) L)) a := by
  let N := retainedCapWindow (R₁+D) L
  let K := fullWindowSurface Γ N
  let hK := fullWindowSurface_le Γ N
  let lK := CoherentLift.restrictLift l K.val.group hK
  obtain ⟨p,hPair,hScreen,u,⟨huA,huR⟩,huX⟩ := hNear
  have hpΓ : p.val.1.1 = Γ := congrArg Prod.fst hPair
  have hpA : p.val.1.2 = a := congrArg Prod.snd hPair
  let lP : SL2Lift (Deck p.val.1.1) := hpΓ.symm ▸ l
  have hBoundP := hBound p hScreen
  obtain ⟨hp,hs,hSep,hLen,hC,hArea,hFr,hDeep⟩ := hScreen
  have huA' : u ∈ axisSet p.val.1.2 := hpA.symm ▸ huA
  have huD : dist UpperHalfPlane.I u ≤ R₁ := by
    simpa only [mem_closedBall,dist_comm] using huR
  have hxD : dist UpperHalfPlane.I p.val.2 ≤ R₁+1/4 :=
    (dist_triangle _ u _).trans (by linarith only [huD,huX,hε])
  have hLengthPos : 0 < pslWaistLength p.val.1.2 := by
    obtain ⟨f,hf,P,hP,hF⟩ := p.property.2.1
    rwa [pslWaistLength_eq_period _ f hf P hP hF]
  have hWidth' : ε ≤ Real.arsinh (1/Real.sinh (pslWaistLength p.val.1.2/2)) := by
    apply hWidth.trans
    apply Real.arsinh_le_arsinh.mpr
    apply one_div_le_one_div_of_le (Real.sinh_pos_iff.mpr (half_pos hLengthPos))
    exact Real.sinh_le_sinh.mpr (by linarith only [hLen.2])
  have hAttach := axis_attached_to_side_of_standard_collar_probe p lP hp hs
    ((infDist_le_dist_of_mem huA').trans_lt ((dist_comm u p.val.2 ▸ huX).trans_le hWidth')) huA'
  have hN : 2 * (R₁+D+L) + 2 ≤ N := by
    have h := le_retainedCapWindow (R₁+D) L
    linarith only [h]
  have hG : (waistSideGroup p).val.group ≤ K.val.group := by
    have h := waistSideGroup_le_fullWindowSurface p lP hs t D (1/4) ht hD (by norm_num)
      hDeep hBoundP N (by linarith only [hN,hxD,hL])
    rw [hpΓ] at h
    exact h
  obtain ⟨y,hy,hOther⟩ := separates_probe_SL p lP hSep
  obtain ⟨q,hq,hqX,_,hpQ,hsQ,_,_,_,hSide,hGroup,_,hClass⟩ :=
    native_separating_waist_reconstructed_in_subgroup_with_class p lP hp hs y hy hOther K
      (hpΓ.symm ▸ hK) hG
  let lQ : SL2Lift (Deck q.val.1.1) := hq.symm ▸ lK
  have hpQ' : IsPrimitiveIn q.val.1.1.val.group q.val.1.2 := by rwa [hq]
  have hsQ' : hasSimpleWaistTrace q.val.1.1 q.val.1.2 := by rwa [hq]
  have hFront := (native_waistLift_closed_geometry q lQ hpQ' hsQ').2
  rw [hSide,hq] at hFront
  obtain ⟨g,v,hv,hGv⟩ := mem_iUnion.mp (hFront hAttach)
  let b := (g : PSL2)*q.val.1.2*(g : PSL2)⁻¹
  have hbAxis : u ∈ axisSet b := by
    change u ∈ axisSet ((g : PSL2)*q.val.1.2*(g : PSL2)⁻¹)
    rw [axisSet_conjugate]
    exact ⟨v,hv,hGv⟩
  have hB : cuspConjugate Γ a b := by
    rw [hpΓ,hpA] at hClass
    obtain ⟨d,hd,he | he⟩ := hClass
    · refine ⟨(g : PSL2)*d,Γ.val.group.mul_mem (hK g.property) hd,Or.inl ?_⟩
      dsimp only [b]
      rw [he]
      group
    · refine ⟨(g : PSL2)*d,Γ.val.group.mul_mem (hK g.property) hd,Or.inr ?_⟩
      dsimp only [b]
      rw [he]
      group
  have hBq : cuspConjugate K q.val.1.2 b := ⟨g.val,g.property,Or.inl rfl⟩
  have hpAΓ : IsPrimitiveIn Γ.val.group a := by rwa [hPair] at hp
  have hsAΓ : hasSimpleWaistTrace Γ a := by rwa [hPair] at hs
  have ha : IsAxial a := hpA ▸ p.property.2.1
  obtain ⟨f,hf,P,hP,hF⟩ := ha
  have hPL : P ≤ L := by
    have h := hLen.2
    rw [hpA,pslWaistLength_eq_period a f hf P hP hF] at h
    exact h
  have hGConj : cuspConjugate K a b :=
    (waist_cuspConjugate_agrees_of_fullWindow Γ K hK N (fullWindowSurface_window_eq Γ N)
      a b hpAΓ.1 hsAΓ f hf P hP hF R₁ R₁ u u huA hbAxis huD huD
      (by linarith only [hN,hPL,hD,hL])).mpr hB
  have hAxes : translatedAxis K a = translatedAxis K q.val.1.2 :=
    (near_translated_axis_eq_of_cuspConjugate K a b hGConj).trans
      (near_translated_axis_eq_of_cuspConjugate K q.val.1.2 b hBq).symm
  have haK : a ∈ K.val.group := by
    have hBoundA : displacement a ≤ 2*R₁+P := by
      have hu := huA
      rw [axisSet_eq_range a f hf P hP hF] at hu
      obtain ⟨s,he⟩ := hu
      have hMove : dist (f s) (a • f s) = P := by
        rw [hF,hf.dist_eq,Real.dist_eq,show s-(s+P) = -P by ring,abs_neg,abs_of_pos hP]
      have hFar := dist_triangle UpperHalfPlane.I (f s) (a • UpperHalfPlane.I)
      have hNear := dist_triangle (f s) (a • f s) (a • UpperHalfPlane.I)
      have hBack := (isometry_smul ℍ a).dist_eq (f s) UpperHalfPlane.I
      have hRoot : dist UpperHalfPlane.I (f s) ≤ R₁ := by rwa [he]
      change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ _
      linarith only [hFar,hNear,hBack,hMove,hRoot,dist_comm (f s) UpperHalfPlane.I]
    exact mem_fullWindowSurface_of_short Γ N a hpAΓ.1 (by linarith only [hBoundA,hN,hD,hPL,hL])
  have hOff : p.val.2 ∉ translatedAxis K a := by
    intro h
    obtain ⟨g,w,hw,he⟩ := mem_iUnion.mp h
    apply p.property.2.2
    refine mem_iUnion.mpr ⟨⟨g.val,?_⟩,w,hpA.symm ▸ hw,he⟩
    rw [hpΓ]
    exact hK g.property
  let r : WaistSideRoot := ⟨((K,a),p.val.2),haK,⟨f,hf,P,hP,hF⟩,hOff⟩
  have hrSide : waistLiftSide r = waistLiftSide p := by
    rw [← hSide]
    change connectedComponentIn (translatedAxis K a)ᶜ p.val.2 =
      connectedComponentIn (translatedAxis q.val.1.1 q.val.1.2)ᶜ q.val.2
    rw [hq,hAxes,hqX]
  have hrGq : waistSideGroup r = waistSideGroup q := by
    apply Subtype.ext
    apply states_eq_of_groups_eq
    change (MulAction.stabilizer (Deck K) (waistLiftSide r)).map K.val.group.subtype =
      (MulAction.stabilizer (Deck q.val.1.1) (waistLiftSide q)).map q.val.1.1.val.group.subtype
    rw [hq,hSide,hrSide]
  have hrGroup := hrGq.trans hGroup
  have hrP : IsPrimitiveIn K.val.group a :=
    ⟨haK,hpAΓ.2.1,fun b hb m hm => hpAΓ.2.2 b (hK hb) m hm⟩
  have hrS : hasSimpleWaistTrace K a := fun b hb h => hsAΓ b (hK hb) h
  have hLenR : pslWaistLength a ∈ Icc d L := by rwa [hpA] at hLen
  have hSepR : waistSeparates r := by
    obtain ⟨z,hz,hzNot⟩ := hSep
    refine ⟨z,?_,?_⟩
    · intro hzK
      obtain ⟨g,v,hv,he⟩ := mem_iUnion.mp hzK
      apply hz
      refine mem_iUnion.mpr ⟨⟨g.val,?_⟩,v,hpA.symm ▸ hv,he⟩
      rw [hpΓ]
      exact hK g.property
    · rintro ⟨b,hb,hbr⟩
      apply hzNot
      refine ⟨b,?_,?_⟩
      · rw [hpΓ]
        exact hK hb
      · apply (clearWaistChord_iff_lift_component p.val.1.1 p.val.1.2 p.property.2.1 _ _).mpr
        change b • z ∈ waistLiftSide p
        rw [← hrSide]
        exact (clearWaistChord_iff_lift_component K a r.property.2.1 _ _).mp hbr
  have hAreaR : waistOpenSideArea r.val.1.1 r.val.1.2 r.val.2 ≠ ⊤ := by
    rw [waistOpenSideArea_eq_of_shared_side r p lK lP hrSide hrGroup]
    exact hArea
  have hDepthR : ¬waistSideDeepCusp r t := by
    change ¬groupDeepCusp (waistSideGroup r) p.val.2 t
    rw [hrGroup]
    exact hDeep
  exact ⟨r,rfl,⟨hrP,hrS,hSepR,hLenR,hrGroup.symm ▸ hC,hAreaR,hrGroup.symm ▸ hFr,hDepthR⟩,
    u,⟨huA,huR⟩,huX⟩

/-- A genuinely nearby finite screened cap always has a retained
interior probe at the same nearby lift of its original waist. Thus the
probe count detects the original cap's unoriented class. -/
theorem nearby_cap_screen_probe_of_original_cap
    (accepts : SurfaceGroup → Prop)
    (k : ℕ) (d L t R₁ ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) (hLog : ε ≤ Real.log 2)
    (hIso : ∀ (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
      (h : IsometricDeckConjugacy p.val.1.1 Δ E)
      (_l : SL2Lift (Deck p.val.1.1)) (_lΔ : SL2Lift (Deck Δ)),
      capSideScreen accepts k d L t p → capSideScreen accepts k d L t (isometricWaistSideRoot p Δ E h))
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hScreen : capSideScreen accepts k d L t p)
    (u : ℍ) (huA : u ∈ axisSet p.val.1.2) (huR : u ∈ closedBall UpperHalfPlane.I R₁) :
    ∃ a : PSL2,
      (∃ q : WaistSideRoot, q.val.1 = (p.val.1.1,a) ∧ capSideScreen accepts k d L t q ∧
        waistAxisCloseToProbe R₁ ε q.val.2 a) ∧ cuspConjugate p.val.1.1 p.val.1.2 a := by
  let Γ := p.val.1.1
  obtain ⟨hp,hs,hSep,hLen,hC,hArea,hFr,hDeep⟩ := hScreen
  obtain ⟨y,hy,hOther⟩ := separates_probe_SL p l hSep
  obtain ⟨q,hq,hX,_,hPrimQ,hSimpleQ,hLenQ,hAxes,hAttach,hSide,hGroup,_,hClass⟩ :=
    native_separating_waist_reconstructed_in_subgroup_with_class p l hp hs y hy hOther Γ
      le_rfl (waistSideStabilizer_le p)
  let lQ : SL2Lift (Deck q.val.1.1) := hq.symm ▸ l
  have hPrQ : IsPrimitiveIn q.val.1.1.val.group q.val.1.2 := by rwa [hq]
  have hSiQ : hasSimpleWaistTrace q.val.1.1 q.val.1.2 := by rwa [hq]
  have hSepQ : waistSeparates q := by
    obtain ⟨z,hz,hn⟩ := hSep
    refine ⟨z,?_,?_⟩
    · rw [hq,hAxes]
      exact hz
    · rintro ⟨b,hb,hbQ⟩
      apply hn
      have hb' : b ∈ Γ.val.group := by rwa [← hq]
      refine ⟨b,hb',?_⟩
      apply (clearWaistChord_iff_lift_component Γ p.val.1.2 p.property.2.1 _ _).mpr
      change b • z ∈ waistLiftSide p
      rw [← hSide]
      exact (clearWaistChord_iff_lift_component q.val.1.1 q.val.1.2 q.property.2.1 _ _).mp hbQ
  have hScreenQ : capSideScreen accepts k d L t q := by
    refine ⟨hPrQ,hSiQ,hSepQ,hLenQ.symm ▸ hLen,hGroup.symm ▸ hC,?_,hGroup.symm ▸ hFr,?_⟩
    · rw [waistOpenSideArea_eq_of_shared_side q p lQ l hSide hGroup]
      exact hArea
    · change ¬groupDeepCusp (waistSideGroup q) q.val.2 t
      rw [hGroup,hX]
      exact hDeep
  have huQ : u ∈ translatedAxis Γ q.val.1.2 := by
    rw [hAxes]
    exact mem_iUnion.mpr ⟨1,u,huA,by simp only [Subgroup.coe_one,one_smul]⟩
  obtain ⟨g,v,hv,hGV⟩ := mem_iUnion.mp huQ
  let E := pslToIsometryHom (g : PSL2)
  let A := Γ.val.group.map pslToIsometryHom
  have hE : E ∈ A := Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩
  have hG : IsometricDeckConjugacy Γ Γ E :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (A.le_normalizer hE)
  let hGQ : IsometricDeckConjugacy q.val.1.1 Γ E := hq.symm ▸ hG
  let r := isometricWaistSideRoot q Γ E hGQ
  have hrΓ : r.val.1.1 = Γ := rfl
  let lr : SL2Lift (Deck r.val.1.1) := hrΓ.symm ▸ l
  have hScreenR := hIso q Γ E hGQ lQ l hScreenQ
  let a₀ : Deck q.val.1.1 := ⟨q.val.1.2,q.property.1⟩
  have hrAxis : axisSet r.val.1.2 = E '' axisSet q.val.1.2 :=
    axisSet_isometricDeckEquiv hGQ a₀ q.property.2.1
  have hrU : u ∈ axisSet r.val.1.2 := by
    rw [hrAxis]
    exact ⟨v,hv,hGV⟩
  have hrAttach : axisSet r.val.1.2 ⊆ frontier (closure (waistLiftSide r)) := by
    rw [hrAxis,waistLiftSide_isometricWaistSideRoot]
    change E.toHomeomorph '' axisSet q.val.1.2 ⊆ frontier (closure (E.toHomeomorph '' waistLiftSide q))
    rw [← E.toHomeomorph.image_closure,← E.toHomeomorph.image_frontier,hSide]
    exact image_mono hAttach
  obtain ⟨s,hsPair,_,hsClose,_,_,hsScreen⟩ :=
    cap_screen_side_has_nearby_probe accepts k d L t ht r lr hScreenR
      u hrU (hrAttach hrU) ε hε hLog univ dense_univ
  have hPairR : r.val.1 = (Γ,r.val.1.2) := Prod.ext hrΓ rfl
  refine ⟨r.val.1.2,⟨s,hsPair.trans hPairR,hsScreen,u,⟨hrU,huR⟩,hsClose⟩,?_⟩
  have hrB : r.val.1.2 = (g : PSL2)*q.val.1.2*(g : PSL2)⁻¹ := by
    apply pslToIsometryHom_injective
    have h := isometricDeckEquiv_hom q.val.1.1 Γ E hGQ a₀
    change pslToIsometryHom r.val.1.2 = E * pslToIsometryHom q.val.1.2 * E⁻¹ at h
    rw [h,map_mul,map_mul,map_inv]
  obtain ⟨b,hb,he | he⟩ := hClass
  · refine ⟨(g : PSL2)*b,Γ.val.group.mul_mem g.property hb,Or.inl ?_⟩
    rw [hrB,he]
    group
  · refine ⟨(g : PSL2)*b,Γ.val.group.mul_mem g.property hb,Or.inr ?_⟩
    rw [hrB,he]
    group

/-- The original marked screen recognizes the original physical near waist. -/
theorem nearby_fricke_probe_of_original_cap
    (hIntrinsic : FrickeScreenIntrinsic S Z σ)
    (k : ℕ) (d L t R₁ ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) (hLog : ε ≤ Real.log 2)
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hScreen : frickeScreenedSide S Z σ k d L t p)
    (u : ℍ) (huA : u ∈ axisSet p.val.1.2) (huR : u ∈ closedBall UpperHalfPlane.I R₁) :
    ∃ a : PSL2, nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε p.val.1.1 a ∧
      cuspConjugate p.val.1.1 p.val.1.2 a :=
  nearby_cap_screen_probe_of_original_cap (groupInFrickeScreen S Z σ) k d L t R₁ ε ht hε hLog
    (fun q Δ E h lq lΔ => (frickeScreenedSide_isometricWaistSideRoot S Z σ hIntrinsic
      k d L t q Δ E h lq lΔ).mpr) p l hScreen u huA huR

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
