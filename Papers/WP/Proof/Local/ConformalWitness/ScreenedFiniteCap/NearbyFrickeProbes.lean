import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeRetainedRadius

/-! A short probe on the actual screened side can be chosen from any
countable dense set. A nearby-waist screen keeps the true original waist
foot, including equality at the closed distance cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel WP.V5.Stage1
open WP.V5.Local.AxisIntersection WP.V5.Local.WindowGroup WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- The radius test sees a point on the actual lifted axis in the closed
external root ball and strictly close to the fixed interior probe. -/
def waistAxisCloseToProbe (R s : ℝ) (x : ℍ) (a : PSL2) : Prop :=
  ∃ u ∈ axisSet a ∩ closedBall UpperHalfPlane.I R, dist u x < s

theorem measurableSet_waistAxisCloseToProbe (R s : ℝ) (x : ℍ) :
    MeasurableSet {a : PSL2 | waistAxisCloseToProbe R s x a} := by
  let Q (j : ℕ) : Set ℍ :=
    closedBall UpperHalfPlane.I R ∩ closedBall x (s - 1 / ((j : ℝ)+1))
  have hQ (j : ℕ) : IsCompact (Q j) :=
    (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hMeas (j : ℕ) : MeasurableSet {a : PSL2 | ∃ u ∈ Q j, u ∈ axisSet a} :=
    (isClosed_exists_mem_compact _ isClosed_axisSet_graph _ (hQ j)).measurableSet
  have he : {a : PSL2 | waistAxisCloseToProbe R s x a} =
      ⋃ j : ℕ, {a : PSL2 | ∃ u ∈ Q j, u ∈ axisSet a} := by
    ext a
    constructor
    · rintro ⟨u,⟨ha,hu⟩,hx⟩
      obtain ⟨j,hj⟩ := exists_nat_gt ((s-dist u x)⁻¹)
      have hd : 0 < s-dist u x := sub_pos.mpr hx
      have hJ : (s-dist u x)⁻¹ ≤ (j : ℝ)+1 := by linarith only [hj]
      have h₁ : 1 / ((j : ℝ)+1) ≤ s-dist u x := by
        rw [div_le_iff₀ (by positivity)]
        rw [inv_le_iff_one_le_mul₀ hd] at hJ
        simpa only [mul_comm] using hJ
      refine mem_iUnion.mpr ⟨j,u,⟨hu,?_⟩,ha⟩
      change dist u x ≤ s - 1 / ((j : ℝ)+1)
      linarith only [h₁]
    · intro h
      obtain ⟨j,u,⟨hu,hx⟩,ha⟩ := mem_iUnion.mp h
      refine ⟨u,⟨ha,hu⟩,?_⟩
      change dist u x ≤ s - 1 / ((j : ℝ)+1) at hx
      exact hx.trans_lt (sub_lt_self _ (by positivity))
  rw [he]
  exact MeasurableSet.iUnion hMeas

private theorem cap_screen_side_move_probe
    (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t : ℝ) (ht : 0 ≤ t) (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (hScreen : capSideScreen accepts k d L t p)
    (u : ℍ) (huA : u ∈ axisSet p.val.1.2)
    (ε : ℝ) (hNon : (ball u ε ∩ waistLiftSide p).Nonempty) (hLog : ε ≤ Real.log 2)
    (P : Set ℍ) (hP : Dense P) :
    ∃ q : WaistSideRoot, q.val.1 = p.val.1 ∧ q.val.2 ∈ P ∧ dist u q.val.2 < ε ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      capSideScreen accepts k d L t q := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let W := waistLiftSide p
  let : T2Space (OrbitSurface Γ) := native_t2Space Γ
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have hU : IsOpen (translatedAxis Γ a)ᶜ := by
    have hEq : translatedAxis Γ a = projection Γ ⁻¹' (projection Γ '' axisSet a) :=
      Set.ext fun z => (projection_mem_trace_iff Γ a z).symm
    rw [hEq,← preimage_compl]
    exact (isCompact_native_waist_trace Γ a p.property.1 p.property.2.1).isClosed.isOpen_compl.preimage
      (continuous_projection Γ)
  have hWO : IsOpen W := hU.connectedComponentIn
  obtain ⟨x,⟨hxω,hxW⟩,hxP⟩ := hP.inter_open_nonempty _ (isOpen_ball.inter hWO) hNon
  have hOff : x ∉ translatedAxis Γ a := connectedComponentIn_subset _ _ hxW
  let q : WaistSideRoot := ⟨((Γ,a),x),p.property.1,p.property.2.1,hOff⟩
  have hSide : waistLiftSide q = W := (connectedComponentIn_eq hxW).symm
  have hGroup : waistSideGroup q = waistSideGroup p := by
    apply Subtype.ext
    apply states_eq_of_groups_eq
    change (MulAction.stabilizer (Deck Γ) (waistLiftSide q)).map Γ.val.group.subtype =
      (MulAction.stabilizer (Deck Γ) W).map Γ.val.group.subtype
    rw [hSide]
  have hDist : dist u x < ε := by simpa only [mem_ball,dist_comm] using hxω
  obtain ⟨hp,hs,hSep,hLen,hC,hArea,hFr,_⟩ := hScreen
  have hDepth : ¬waistSideDeepCusp q t := by
    intro hd
    have hu : u ∈ translatedAxis Γ a :=
      mem_iUnion.mpr ⟨1,u,huA,by simp only [Subgroup.coe_one,one_smul]⟩
    have h := standard_cusp_waist_distance_lower q Γ le_rfl l hs t ht u x hu hd
    rw [dist_comm] at h
    exact (not_lt_of_ge h) (hDist.trans_le hLog)
  have hSep' : waistSeparates q := by
    obtain ⟨y,hy,hn⟩ := hSep
    refine ⟨y,hy,?_⟩
    rintro ⟨b,hb,hbq⟩
    refine hn ⟨b,hb,?_⟩
    apply (clearWaistChord_iff_lift_component Γ a p.property.2.1 p.val.2 (b • y)).mpr
    change b • y ∈ waistLiftSide p
    rw [← show waistLiftSide q = waistLiftSide p from hSide]
    exact (clearWaistChord_iff_lift_component Γ a p.property.2.1 x (b • y)).mp hbq
  refine ⟨q,rfl,hxP,hDist,hSide,hGroup,hp,hs,hSep',hLen,hGroup.symm ▸ hC,?_,
    hGroup.symm ▸ hFr,hDepth⟩
  rw [waistOpenSideArea_eq_of_shared_side q p l l hSide hGroup]
  exact hArea


/-- An attached physical waist point admits a point of any dense set on
the same retained open side, within the waist-to-cusp separation. -/
theorem cap_screen_side_has_nearby_probe
    (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t : ℝ) (ht : 0 ≤ t) (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (hScreen : capSideScreen accepts k d L t p)
    (u : ℍ) (huA : u ∈ axisSet p.val.1.2) (huF : u ∈ frontier (closure (waistLiftSide p)))
    (ε : ℝ) (hε : 0 < ε) (hLog : ε ≤ Real.log 2)
    (P : Set ℍ) (hP : Dense P) :
    ∃ q : WaistSideRoot, q.val.1 = p.val.1 ∧ q.val.2 ∈ P ∧ dist u q.val.2 < ε ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      capSideScreen accepts k d L t q := by
  have huC : u ∈ closure (waistLiftSide p) := isClosed_closure.frontier_subset huF
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp huC ε hε
  have hNon : (ball u ε ∩ waistLiftSide p).Nonempty :=
    ⟨x,by simpa only [mem_ball,dist_comm] using hd,hx⟩
  exact cap_screen_side_move_probe accepts k d L t ht p l hScreen u huA ε hNon hLog P hP

/-- The attached physical waist admits the original retained probe. -/
theorem fricke_screened_side_has_nearby_probe
    (k : ℕ) (d L t : ℝ) (ht : 0 ≤ t) (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (hScreen : frickeScreenedSide S Z σ k d L t p)
    (u : ℍ) (huA : u ∈ axisSet p.val.1.2) (huF : u ∈ frontier (closure (waistLiftSide p)))
    (ε : ℝ) (hε : 0 < ε) (hLog : ε ≤ Real.log 2)
    (P : Set ℍ) (hP : Dense P) :
    ∃ q : WaistSideRoot, q.val.1 = p.val.1 ∧ q.val.2 ∈ P ∧ dist u q.val.2 < ε ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      frickeScreenedSide S Z σ k d L t q :=
  cap_screen_side_has_nearby_probe (groupInFrickeScreen S Z σ) k d L t ht p l hScreen
    u huA huF ε hε hLog P hP

/-- A screened nearby representative has a physical retained probe
strictly inside the side and close to its actual nearby lifted waist. -/
def nearbyFrickeScreenedWaist (k : ℕ) (d L t R ε : ℝ) (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  ∃ p : WaistSideRoot, p.val.1 = (Γ,a) ∧ frickeScreenedSide S Z σ k d L t p ∧
    waistAxisCloseToProbe R ε p.val.2 a

/-- A countable dense survey detects exactly the same nearby cap probes.
The closed bound R on the physical waist point is kept throughout. -/
theorem measurableSet_nearbyFrickeScreenedWaist
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t R₁ ε : ℝ) (ht : 0 ≤ t) (hε : ε ≤ Real.log 2) :
    MeasurableSet {q : SurfaceGroup × PSL2 |
      nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε q.1 q.2} := by
  let A : Set WaistSideRoot := {p | frickeScreenedSide S Z σ k d L t p}
  have hA : MeasurableSet A := measurableSet_frickeScreenedSide S Z σ b hb hσ k d L t
  have hRoot : MeasurableEmbedding (fun p : WaistSideRoot => p.val) :=
    MeasurableEmbedding.subtype_coe measurableSet_waistSideRoot
  obtain ⟨P,hP,hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  let T (x : ℍ) : Set (SurfaceGroup × PSL2) :=
    ((fun q : SurfaceGroup × PSL2 => (q,x)) ⁻¹' ((fun p : WaistSideRoot => p.val) '' A)) ∩
      Prod.snd ⁻¹' {a : PSL2 | waistAxisCloseToProbe R₁ ε x a}
  have hTest (x : ℍ) : MeasurableSet (T x) :=
    ((hRoot.measurableSet_image.mpr hA).preimage (measurable_id.prodMk measurable_const)).inter
      ((measurableSet_waistAxisCloseToProbe R₁ ε x).preimage measurable_snd)
  have he : {q : SurfaceGroup × PSL2 |
      nearbyFrickeScreenedWaist S Z σ k d L t R₁ ε q.1 q.2} = ⋃ x ∈ P, T x := by
    ext q
    constructor
    · rintro ⟨p,hPair,hScreen,u,⟨huA,huR⟩,huX⟩
      have hNon : (ball u ε ∩ waistLiftSide p).Nonempty := ⟨p.val.2,
        by simpa only [mem_ball,dist_comm] using huX,mem_connectedComponentIn p.property.2.2⟩
      have huA' : u ∈ axisSet p.val.1.2 := by rwa [hPair]
      let Γ := p.val.1.1
      let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
      obtain ⟨p',hp',hSurvey,hClose,_,_,hScreen'⟩ :=
        cap_screen_side_move_probe (groupInFrickeScreen S Z σ) k d L t ht p l hScreen
          u huA' ε hNon hε P hDense
      refine mem_iUnion₂.mpr ⟨p'.val.2,hSurvey,⟨⟨p',hScreen',?_⟩,u,⟨huA,huR⟩,hClose⟩⟩
      exact Prod.ext (hp'.trans hPair) rfl
    · intro h
      obtain ⟨x,_,⟨⟨p,hp,hEq⟩,hNear⟩⟩ := mem_iUnion₂.mp h
      have heq : p.val.2 = x := congrArg Prod.snd hEq
      exact ⟨p,congrArg Prod.fst hEq,hp,heq.symm ▸ hNear⟩
  rw [he]
  exact MeasurableSet.biUnion hP (fun x _ => hTest x)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
