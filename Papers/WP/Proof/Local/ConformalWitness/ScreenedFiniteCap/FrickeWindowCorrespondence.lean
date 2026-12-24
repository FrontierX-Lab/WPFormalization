import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicSideArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.AttachedShortWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistClassWindow

/-! The retained rooted cap count is determined by the original subgroup
obtained from the genuinely identifiable short full holonomy window. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.WindowGroup WP.V5.Local.Factorial WP.V5.Local.Statements WP.V5.Stage1
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

private theorem waistSeparates_SL_witness (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hSep : waistSeparates p) :
    ∃ y : SLOrbit l.group, y ∉ slProjection l.group '' axisSet p.val.1.2 ∧
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y := by
  obtain ⟨z, hz, hOther⟩ := hSep
  have hNot : slProjection l.group z ∉ slProjection l.group '' axisSet p.val.1.2 := by
    rintro ⟨w, hw, he⟩
    obtain ⟨b, hb⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group w z).mp he
    exact hz (mem_iUnion.mpr ⟨l.equivalence b, w, hw,
      (CoherentLift.lift_action (Deck p.val.1.1) l b w).trans hb⟩)
  refine ⟨slProjection l.group z, hNot, fun he => hOther ?_⟩
  apply (sameWaistSide_iff_original_component p.val.1.1 l p.val.1.2 p.property.1
    p.property.2.1 p.val.2 z).mpr
  rw [he]
  exact mem_connectedComponentIn hNot

private theorem waistSeparates_of_subgroup_shared_lift (p q : WaistSideRoot)
    (hSub : q.val.1.1.val.group ≤ p.val.1.1.val.group)
    (hAxis : translatedAxis p.val.1.1 q.val.1.2 = translatedAxis p.val.1.1 p.val.1.2)
    (hLift : waistLiftSide q = waistLiftSide p) (hSep : waistSeparates p) :
    waistSeparates q := by
  obtain ⟨y, hy, hn⟩ := hSep
  refine ⟨y, ?_, ?_⟩
  · intro hyQ
    rw [← hAxis] at hy
    obtain ⟨g, z, hz, hzy⟩ := mem_iUnion.mp hyQ
    exact hy (mem_iUnion.mpr ⟨⟨g.val, hSub g.property⟩, z, hz, hzy⟩)
  · rintro ⟨g, hg, hQ⟩
    apply hn
    refine ⟨g, hSub hg, ?_⟩
    apply (clearWaistChord_iff_lift_component _ _ p.property.2.1 _ _).mpr
    have hQ' : g • y ∈ waistLiftSide q :=
      (clearWaistChord_iff_lift_component _ _ q.property.2.1 _ _).mp hQ
    change g • y ∈ waistLiftSide p
    exact hLift ▸ hQ'

/-- The original geometric side conditions with a test of its literal
embedded stabilizer. The reconstruction below keeps that very group. -/
def capSideScreen (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) : Prop :=
  IsPrimitiveIn p.val.1.1.val.group p.val.1.2 ∧
    hasSimpleWaistTrace p.val.1.1 p.val.1.2 ∧
    waistSeparates p ∧ pslWaistLength p.val.1.2 ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup p) k ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (k+1)) ∧
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤ ∧
    accepts (waistSideGroup p) ∧ ¬waistSideDeepCusp p t

def rootedCapScreenWaist (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t B : ℝ)
    (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  displacement a ≤ B ∧ ∃ p : WaistSideRoot, p.val = ((Γ,a),UpperHalfPlane.I) ∧
    capSideScreen accepts k d L t p

def hasAtLeastRootedCapScreenWaists (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t B : ℝ)
    (Γ : SurfaceGroup) (j : ℕ) : Prop :=
  ∃ a : Fin j → PSL2, (∀ i, rootedCapScreenWaist accepts k d L t B Γ (a i)) ∧
    Pairwise fun i l => ¬cuspConjugate Γ (a i) (a l)

def rootedCapScreenCount (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t B : ℝ)
    (Γ : SurfaceGroup) : ℕ :=
  sSup {j | hasAtLeastRootedCapScreenWaists accepts k d L t B Γ j}

private theorem capSideScreen_of_shared_cap (accepts : SurfaceGroup → Prop) (k : ℕ) (d L t : ℝ) (p q : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (l' : SL2Lift (Deck q.val.1.1))
    (hP : capSideScreen accepts k d L t p)
    (hPrim : IsPrimitiveIn q.val.1.1.val.group q.val.1.2)
    (hS : hasSimpleWaistTrace q.val.1.1 q.val.1.2) (hSep : waistSeparates q)
    (hLen : pslWaistLength q.val.1.2 = pslWaistLength p.val.1.2)
    (hRoot : q.val.2 = p.val.2)
    (hSide : waistLiftSide q = waistLiftSide p) (hGroup : waistSideGroup q = waistSideGroup p) :
    capSideScreen accepts k d L t q := by
  obtain ⟨hp, hs, hsep, hlen, hC, hArea, hFr, hT⟩ := hP
  refine ⟨hPrim, hS, hSep, hLen.symm ▸ hlen, hGroup.symm ▸ hC, ?_, hGroup.symm ▸ hFr, ?_⟩
  · rw [waistOpenSideArea_eq_of_shared_side q p l' l hSide hGroup]
    exact hArea
  · change ¬groupDeepCusp (waistSideGroup q) q.val.2 t
    rw [hGroup, hRoot]
    exact hT

private theorem cuspConjugate_mono {Γ K : SurfaceGroup} (hK : K.val.group ≤ Γ.val.group)
    {a b : PSL2} (h : cuspConjugate K a b) : cuspConjugate Γ a b := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hK hg, he⟩

private theorem cuspConjugate_symm {Γ : SurfaceGroup} {a b : PSL2}
    (h : cuspConjugate Γ a b) : cuspConjugate Γ b a := by
  obtain ⟨g, hg, h | h⟩ := h
  · refine ⟨g⁻¹, Γ.val.group.inv_mem hg, Or.inl ?_⟩
    rw [h]
    group
  · refine ⟨g⁻¹, Γ.val.group.inv_mem hg, Or.inr ?_⟩
    rw [h]
    group

private theorem cuspConjugate_trans {Γ : SurfaceGroup} {a b c : PSL2}
    (h : cuspConjugate Γ a b) (h' : cuspConjugate Γ b c) : cuspConjugate Γ a c := by
  obtain ⟨g, hg, h | h⟩ := h <;> obtain ⟨f, hf, h' | h'⟩ := h'
  · refine ⟨f * g, Γ.val.group.mul_mem hf hg, Or.inl ?_⟩
    rw [h', h]
    group
  · refine ⟨f * g, Γ.val.group.mul_mem hf hg, Or.inr ?_⟩
    rw [h', h]
    group
  · refine ⟨f * g, Γ.val.group.mul_mem hf hg, Or.inr ?_⟩
    rw [h', h]
    group
  · refine ⟨f * g, Γ.val.group.mul_mem hf hg, Or.inl ?_⟩
    rw [h', h]
    group

variable (accepts : SurfaceGroup → Prop)

/-- Choosing new representatives of distinct original unoriented waist
classes preserves pairwise distinctness. -/
theorem cuspConjugate_pairwise_of_matches {ι : Type*} {Γ : SurfaceGroup}
    (a b : ι → PSL2) (h : ∀ i, cuspConjugate Γ (a i) (b i))
    (hd : Pairwise fun i j => ¬cuspConjugate Γ (a i) (a j)) :
    Pairwise fun i j => ¬cuspConjugate Γ (b i) (b j) := by
  intro i j hij he
  exact hd hij (cuspConjugate_trans (cuspConjugate_trans (h i) he) (cuspConjugate_symm (h j)))

/-- Exact uniform covering radius, in the intrinsic retained cap, supplied
by compactness of the geometric screen. This statement is separate from
the count correspondence. -/
def CapScreenRetainedBound (k : ℕ) (d L t D : ℝ) : Prop :=
  ∀ p : WaistSideRoot, capSideScreen accepts k d L t p →
    ∀ z ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) z) (projection (waistSideGroup p) p.val.2) ≤ D

private theorem screen_reconstruct_attached
    (k : ℕ) (d L t : ℝ)
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hP : capSideScreen accepts k d L t p)
    (K : SurfaceGroup) (hK : K.val.group ≤ p.val.1.1.val.group)
    (hGK : (waistSideGroup p).val.group ≤ K.val.group) :
    ∃ q : WaistSideRoot, q.val.1.1 = K ∧ q.val.2 = p.val.2 ∧
      capSideScreen accepts k d L t q ∧
      axisSet q.val.1.2 ⊆ frontier (closure (waistLiftSide q)) ∧
      cuspConjugate p.val.1.1 p.val.1.2 q.val.1.2 := by
  obtain ⟨y, hy, hSep⟩ := waistSeparates_SL_witness p l hP.2.2.1
  obtain ⟨q, hq, hx, hpOrig, hpK, hsK, hLen, hAxis, hAttach, hSide, hGroup, _, hClass⟩ :=
    native_separating_waist_reconstructed_in_subgroup_with_class p l hP.1 hP.2.1
      y hy hSep K hK hGK
  have hSub : q.val.1.1.val.group ≤ p.val.1.1.val.group := hq ▸ hK
  let lQ := CoherentLift.restrictLift l q.val.1.1.val.group hSub
  have hQ := capSideScreen_of_shared_cap accepts k d L t p q l lQ hP
    (hq.symm ▸ hpK) (hq.symm ▸ hsK)
    (waistSeparates_of_subgroup_shared_lift p q hSub hAxis hSide hP.2.2.1)
    hLen hx hSide hGroup
  exact ⟨q, hq, hx, hQ, hSide.symm ▸ hAttach, hClass⟩

/-- An actual cap candidate in any qualifying embedded subgroup admits an
attached representative in the sharp original waist budget. -/
private theorem screen_bounded_attached_representative
    (k : ℕ) (d L t D : ℝ) (ht : 0 ≤ t)
    (hBound : CapScreenRetainedBound accepts k d L t D)
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1)) (hI : p.val.2 = UpperHalfPlane.I)
    (hP : capSideScreen accepts k d L t p)
    (hAttach : axisSet p.val.1.2 ⊆ frontier (closure (waistLiftSide p))) :
    ∃ q : WaistSideRoot, q.val.1.1 = p.val.1.1 ∧ q.val.2 = UpperHalfPlane.I ∧
      capSideScreen accepts k d L t q ∧
      cuspConjugate p.val.1.1 p.val.1.2 q.val.1.2 ∧
      displacement q.val.1.2 ≤ 2 * D + L ∧
      ∃ (f : ℝ → ℍ) (P : ℝ), Isometry f ∧ 0 < P ∧ P ≤ L ∧
        (∀ s, q.val.1.2 • f s = f (s + P)) ∧
        f 0 ∈ frontier (closure (waistLiftSide q)) ∧ dist UpperHalfPlane.I (f 0) ≤ D := by
  obtain ⟨q, b, hq, hp, hs, hLen, hAxis, hSide, hGroup, hR, f, P, hf, hP₀, hPq, hTr, hF, hDist⟩ :=
    attached_waist_has_bounded_representative p l hP.1 hP.2.1 hAttach t D 0 ht le_rfl (hBound p hP)
  have hΓ : q.val.1.1 = p.val.1.1 := by
    have h := congrArg (fun z : (SurfaceGroup × PSL2) × ℍ => z.1.1) hq
    exact h
  have hX : q.val.2 = p.val.2 := by
    have h := congrArg Prod.snd hq
    exact h
  have hSub : q.val.1.1.val.group ≤ p.val.1.1.val.group := by rw [hΓ]
  have hSep := waistSeparates_of_subgroup_shared_lift p q hSub hAxis hSide hP.2.2.1
  let lQ : SL2Lift (Deck q.val.1.1) := hΓ.symm ▸ l
  have hQ := capSideScreen_of_shared_cap accepts k d L t p q l lQ hP
    (hΓ.symm ▸ hp) (hΓ.symm ▸ hs) hSep hLen hX hSide hGroup
  have hConj : cuspConjugate p.val.1.1 p.val.1.2 q.val.1.2 :=
    ⟨(b : PSL2), waistSideStabilizer_le p b.property,
      Or.inl (congrArg (fun z : (SurfaceGroup × PSL2) × ℍ => z.1.2) hq)⟩
  have hPL : P ≤ L := hPq ▸ hP.2.2.2.1.2
  have hNear : dist UpperHalfPlane.I (f 0) ≤ D := by
    rw [hI, dist_self, zero_add, add_zero] at hDist
    exact hDist
  have hMove : dist (f 0) (q.val.1.2 • f 0) = P := by
    rw [hTr, hf.dist_eq, Real.dist_eq, zero_add, zero_sub, abs_neg, abs_of_pos hP₀]
  have hLast : dist (q.val.1.2 • f 0) (q.val.1.2 • UpperHalfPlane.I) ≤ D := by
    rw [(isometry_smul ℍ q.val.1.2).dist_eq, dist_comm]
    exact hNear
  have hDsp : displacement q.val.1.2 ≤ 2 * D + L := by
    change dist UpperHalfPlane.I (q.val.1.2 • UpperHalfPlane.I) ≤ _
    linarith only [dist_triangle UpperHalfPlane.I (f 0) (q.val.1.2 • UpperHalfPlane.I),
      dist_triangle (f 0) (q.val.1.2 • f 0) (q.val.1.2 • UpperHalfPlane.I), hNear, hMove, hLast, hPL]
  exact ⟨q, hΓ, hX.trans hI, hQ, hConj, hDsp, f, P, hf, hP₀, hPL, hTr, hF, hNear⟩

/-- Every finite family of distinct accepted physical cap waists has the
same number of actual representatives within displacement 2D+L. -/
theorem rooted_cap_short_witnesses_of_full_family
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (k : ℕ) (d L t D : ℝ) (ht : 0 ≤ t)
    (hBound : CapScreenRetainedBound accepts k d L t D) {m : ℕ}
    (p : Fin m → WaistSideRoot)
    (hG : ∀ i, (p i).val.1.1 = Γ) (hX : ∀ i, (p i).val.2 = UpperHalfPlane.I)
    (hScreen : ∀ i, capSideScreen accepts k d L t (p i))
    (hDist : Pairwise fun i i' => ¬cuspConjugate Γ (p i).val.1.2 (p i').val.1.2) :
    hasAtLeastRootedCapScreenWaists accepts k d L t (2*D+L) Γ m := by
  have hWitness (i : Fin m) : ∃ a : PSL2, rootedCapScreenWaist accepts k d L t (2*D+L) Γ a ∧
      cuspConjugate Γ (p i).val.1.2 a := by
    let lP : SL2Lift (Deck (p i).val.1.1) := (hG i).symm ▸ l
    obtain ⟨q,hq,hQx,hQ,hA,hCQ⟩ := screen_reconstruct_attached accepts k d L t (p i) lP
      (hScreen i) (p i).val.1.1 le_rfl (waistSideStabilizer_le (p i))
    let lQ : SL2Lift (Deck q.val.1.1) := hq.symm ▸ lP
    obtain ⟨b,hb,hbI,hB,hCB,hDisp,_⟩ := screen_bounded_attached_representative accepts k d L t D
      ht hBound q lQ (hQx.trans (hX i)) hQ hA
    have he : b.val.1.1 = Γ := hb.trans (hq.trans (hG i))
    refine ⟨b.val.1.2,⟨hDisp,b,Prod.ext (Prod.ext he rfl) hbI,hB⟩,?_⟩
    have hC₁ : cuspConjugate Γ (p i).val.1.2 q.val.1.2 := (hG i) ▸ hCQ
    have hC₂ : cuspConjugate Γ q.val.1.2 b.val.1.2 := (hq.trans (hG i)) ▸ hCB
    exact cuspConjugate_trans hC₁ hC₂
  choose a ha hClass using hWitness
  refine ⟨a,ha,?_⟩
  intro i i' hi hConj
  exact hDist hi (cuspConjugate_trans (hClass i)
    (cuspConjugate_trans hConj (cuspConjugate_symm (hClass i'))))

/-- The counts agree in both directions, including distinct original
unoriented classes and the sharp cutoff (2D+L). -/
theorem rooted_cap_screen_count_eq_short_window
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (k : ℕ) (d L t D : ℝ)
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : CapScreenRetainedBound accepts k d L t D) :
    rootedCapScreenCount accepts k d L t (2 * D + L) Γ =
      rootedCapScreenCount accepts k d L t (2 * D + L)
        (fullWindowSurface Γ (retainedCapWindow D L)) := by
  let N := retainedCapWindow D L
  let K := fullWindowSurface Γ N
  let T (H : SurfaceGroup) (a : PSL2) := rootedCapScreenWaist accepts k d L t (2 * D + L) H a
  have hK : K.val.group ≤ Γ.val.group := fullWindowSurface_le Γ N
  let lK := CoherentLift.restrictLift l K.val.group hK
  have hn : 2 * (D + L) + 2 ≤ N := le_retainedCapWindow D L
  have hΓK (a : PSL2) (ha : T Γ a) : ∃ b : PSL2, T K b ∧ cuspConjugate Γ a b := by
    obtain ⟨_, ⟨u, hu⟩, he, hp⟩ := ha
    change u = ((Γ, a), UpperHalfPlane.I) at he
    subst u
    let p : WaistSideRoot := ⟨((Γ, a), UpperHalfPlane.I), hu⟩
    have hR : ¬waistSideDeepCusp p t := hp.2.2.2.2.2.2.2
    have hS : hasSimpleWaistTrace Γ a := hp.2.1
    have hBudget : 2 * (dist UpperHalfPlane.I p.val.2 + (D + 1 / 2)) ≤ N := by
      change 2 * (dist UpperHalfPlane.I UpperHalfPlane.I + (D + 1 / 2)) ≤ N
      rw [dist_self]
      linarith only [hn, hL]
    have hSub := waistSideGroup_le_fullWindowSurface p l hS t D (1 / 2)
      ht hD (by norm_num) hR (hBound p hp) N hBudget
    obtain ⟨q, hq, hX, hQ, hAttach, hCQ⟩ :=
      screen_reconstruct_attached accepts k d L t p l hp K hK hSub
    let lQ : SL2Lift (Deck q.val.1.1) := hq.symm ▸ lK
    obtain ⟨b, hb, hbI, hB, hBConj, hdsp, _⟩ :=
      screen_bounded_attached_representative accepts k d L t D ht hBound q lQ hX hQ hAttach
    have hBK : b.val.1.1 = K := hb.trans hq
    have hBΓ : cuspConjugate K q.val.1.2 b.val.1.2 := by rwa [hq] at hBConj
    refine ⟨b.val.1.2, ⟨hdsp, b, ?_, hB⟩, cuspConjugate_trans hCQ (cuspConjugate_mono hK hBΓ)⟩
    exact Prod.ext (Prod.ext hBK rfl) hbI
  have hKΓ (a : PSL2) (ha : T K a) :
      ∃ b : PSL2, T Γ b ∧ cuspConjugate K a b ∧
        ∃ (f : ℝ → ℍ) (P : ℝ), Isometry f ∧ 0 < P ∧ P ≤ L ∧
          (∀ s, b • f s = f (s + P)) ∧ dist UpperHalfPlane.I (f 0) ≤ D := by
    obtain ⟨_, ⟨u, hu⟩, he, hp⟩ := ha
    change u = ((K, a), UpperHalfPlane.I) at he
    subst u
    let p : WaistSideRoot := ⟨((K, a), UpperHalfPlane.I), hu⟩
    obtain ⟨q, hq, hX, hQ, hAttach, hCQ⟩ :=
      screen_reconstruct_attached accepts k d L t p lK hp K le_rfl (waistSideStabilizer_le p)
    let lQ : SL2Lift (Deck q.val.1.1) := hq.symm ▸ lK
    obtain ⟨b, hb, hbI, hB, hBConj, hdsp, f, P, hf, hP, hPL, hTr, hF, hNear⟩ :=
      screen_bounded_attached_representative accepts k d L t D ht hBound q lQ hX hQ hAttach
    have hBK : b.val.1.1 = K := hb.trans hq
    let lB : SL2Lift (Deck b.val.1.1) := hBK.symm ▸ lK
    obtain ⟨y, hy, hSep⟩ := waistSeparates_SL_witness b lB hB.2.2.1
    have hRoot : ¬waistSideDeepCusp b t := hB.2.2.2.2.2.2.2
    have hFnear : dist UpperHalfPlane.I (f 0) ≤ D + 1 / 2 := by linarith only [hNear]
    obtain ⟨r, hr, hpR, hsR, hSide, hGroup, _, hOther⟩ :=
      native_rooted_cap_extends_from_short_window Γ l b t D L ht hD hL hBK lB hbI
        hB.1 hB.2.1 hRoot f hf P hP hPL hTr 0 hFnear hF y hy hSep (hBound b hB)
    have hRG : r.val.1.1 = Γ := by
      have h := congrArg (fun z : (SurfaceGroup × PSL2) × ℍ => z.1.1) hr
      exact h
    have hRA : r.val.1.2 = b.val.1.2 := by
      have h := congrArg (fun z : (SurfaceGroup × PSL2) × ℍ => z.1.2) hr
      exact h
    have hRI : r.val.2 = UpperHalfPlane.I := by
      have h := congrArg Prod.snd hr
      exact h
    let lR : SL2Lift (Deck r.val.1.1) := hRG.symm ▸ l
    have hSepR : waistSeparates r := (waistSeparates_iff_actual_other_component r lR).mpr (by
      rw [hRG]
      exact hOther)
    have hR := capSideScreen_of_shared_cap accepts k d L t b r lB lR hB
      (hRG.symm ▸ hpR) (hRG.symm ▸ hsR) hSepR (congrArg pslWaistLength hRA)
      (hRI.trans hbI.symm) hSide hGroup
    rw [hq] at hBConj
    refine ⟨b.val.1.2, ⟨hdsp, r, hr, hR⟩, cuspConjugate_trans hCQ hBConj,
      f, P, hf, hP, hPL, hTr, hNear⟩
  apply congrArg sSup
  ext j
  change hasAtLeastRootedCapScreenWaists accepts k d L t (2 * D + L) Γ j ↔
    hasAtLeastRootedCapScreenWaists accepts k d L t (2 * D + L) K j
  constructor
  · rintro ⟨a, ha, hDist⟩
    choose b hb hClass using fun i => hΓK (a i) (ha i)
    refine ⟨b, hb, fun i m him he => hDist him ?_⟩
    exact cuspConjugate_trans (cuspConjugate_trans (hClass i) (cuspConjugate_mono hK he))
      (cuspConjugate_symm (hClass m))
  · rintro ⟨a, ha, hDist⟩
    choose b hb hClass hNear using fun i => hKΓ (a i) (ha i)
    refine ⟨b, hb, fun i m him he => hDist him ?_⟩
    obtain ⟨f, P, hf, hP, hPL, hTr, hN⟩ := hNear i
    obtain ⟨g, Q, hg, hQ, _, hTrQ, hNQ⟩ := hNear m
    have hA : f 0 ∈ axisSet (b i) := by
      rw [axisSet_eq_range _ _ hf _ hP hTr]
      exact mem_range_self _
    have hB : g 0 ∈ axisSet (b m) := by
      rw [axisSet_eq_range _ _ hg _ hQ hTrQ]
      exact mem_range_self _
    obtain ⟨_, p, hp, hP'⟩ := hb i
    have hPrim := hP'.1
    have hS := hP'.2.1
    rw [hp] at hPrim hS
    have hBud : D + D + P ≤ N := by linarith only [hn, hPL, hL]
    have hEq := (waist_cuspConjugate_agrees_of_fullWindow Γ K hK N (fullWindowSurface_window_eq Γ N)
      (b i) (b m) hPrim.1 hS f hf P hP hTr D D (f 0) (g 0) hA hB hN hNQ hBud).mpr he
    exact cuspConjugate_trans (cuspConjugate_trans (hClass i) hEq) (cuspConjugate_symm (hClass m))

section FrickeSpecialization

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- Uniform intrinsic retained radius on the original Fricke screen. -/
def FrickeScreenRetainedBound (k : ℕ) (d L t D : ℝ) : Prop :=
  ∀ p : WaistSideRoot, frickeScreenedSide S Z σ k d L t p →
    ∀ z ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) z) (projection (waistSideGroup p) p.val.2) ≤ D

theorem rooted_fricke_count_eq_short_window
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (k : ℕ) (d L t D : ℝ)
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hBound : FrickeScreenRetainedBound S Z σ k d L t D) :
    rootFrickeScreenedWaistCount S Z σ k d L t (2 * D + L) Γ =
      rootFrickeScreenedWaistCount S Z σ k d L t (2 * D + L)
        (fullWindowSurface Γ (retainedCapWindow D L)) :=
  rooted_cap_screen_count_eq_short_window (groupInFrickeScreen S Z σ) Γ l k d L t D ht hD hL hBound

end FrickeSpecialization

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
