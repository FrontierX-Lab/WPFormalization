import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeSideReconstruction

/-! In the reverse direction, an actual bounded cap recovered in the
primitive-ball subgroup embeds into the original ambient side. Away
from the bounded retained region, the same unit horoballs exclude all
extra lifts of the original simple waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise NNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.BallBorel WP.V5.Local.Factorial WP.V5.Local.WindowGroup WP.V5.Local.AxisIntersection
open WP.V5.Local.Statements
open WP.V5.Stage1 WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "slProjection_eq_iff" => WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff

private theorem translatedAxis_smul_mem (Γ : SurfaceGroup) (a : PSL2) (g : Deck Γ)
    {z : ℍ} (hz : z ∈ translatedAxis Γ a) : (g : PSL2) • z ∈ translatedAxis Γ a := by
  obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨g * b, w, hw, by simp only [Subgroup.coe_mul, mul_smul]⟩

private theorem translatedAxis_mono_group {K Γ : SurfaceGroup} (hK : K.val.group ≤ Γ.val.group)
    (a : PSL2) : translatedAxis K a ⊆ translatedAxis Γ a := by
  intro z hz
  obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨b.val, hK b.property⟩, w, hw, rfl⟩

/-- A point in a standard cusp tail admits a unit frame for its actual
lifted primitive parabolic. -/
theorem cusp_point_has_unit_lift (H : SurfaceGroup) (l : SL2Lift (Deck H)) (x : ℍ) (t : ℝ)
    (h : groupDeepCusp H x t) :
    ∃ b : l.group, ∃ P : SL(2, ℝ),
      (inFrame P b = unipotent 1 ∨ inFrame P b = -unipotent 1) ∧
      Real.exp t < (P⁻¹ • x).im := by
  obtain ⟨g, P, _, hFrame, hDepth⟩ := groupDeepCusp_iff_standard_horoballs H l
  obtain ⟨c, z, ⟨w, hw, rfl⟩, hz⟩ := mem_iUnion.mp ((hDepth x t).mp h)
  obtain ⟨a, ha⟩ := (slProjection_eq_iff l.group (P c • w) x).mp hz
  let Q := (a : SL(2, ℝ)) * P c
  let b : l.group := a * (g c).val * a⁻¹
  have he : inFrame Q (b : SL(2, ℝ)) = inFrame (P c) (g c).val := by
    simp only [Q, b, inFrame, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  refine ⟨b, Q, he.symm ▸ hFrame c, ?_⟩
  have hQ : Q • w = x := by change (a * P c : SL(2, ℝ)) • w = x; rw [mul_smul]; exact ha
  simpa only [← hQ, inv_smul_smul] using hw.2

/-- Small-window reconstruction respects the entire original lifted
component, including all omitted standard open cusp tails. -/
theorem waistLiftSide_eq_ambient_of_preserved_window
    (p : WaistSideRoot) (Γ : SurfaceGroup) (hSub : p.val.1.1.val.group ≤ Γ.val.group)
    (l : SL2Lift (Deck Γ)) (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (n : ℕ) (hWindow : actualFullWindow p.val.1.1 n = actualFullWindow Γ n)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ r, p.val.1.2 • f r = f (r + P))
    (R₀ R D ε t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t)
    (z₀ : ℍ) (hz : z₀ ∈ axisSet p.val.1.2) (hzR : dist UpperHalfPlane.I z₀ ≤ R₀)
    (hxR : dist UpperHalfPlane.I p.val.2 ≤ R)
    (hSimpleBudget : 2 * (R₀ + P) ≤ n) (hPointBudget : R₀ + (R + D + ε) + P ≤ n)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D) :
    waistLiftSide p = connectedComponentIn (translatedAxis Γ p.val.1.2)ᶜ p.val.2 := by
  let K := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let H := waistSideGroup p
  have haΓ : a ∈ Γ.val.group := hSub p.property.1
  obtain ⟨s, hs⟩ : z₀ ∈ range f := by
    rw [← axisSet_eq_range a f hf P hP hTrans]
    exact hz
  have hsR : dist UpperHalfPlane.I (f s) ≤ R₀ := hs ▸ hzR
  have hsΓ : hasSimpleWaistTrace Γ a :=
    (hasSimpleWaistTrace_agrees_of_fullWindow n hWindow a p.property.1 haΓ f hf P hP hTrans
      R₀ s hsR hSimpleBudget).mp hSimple
  let b := l.equivalence.symm (⟨a, haΓ⟩ : Deck Γ)
  have hb : (l.equivalence b : PSL2) = a := by simp only [b, MulEquiv.apply_symm_apply]
  let lH := CoherentLift.restrictLift l H.val.group ((waistSideStabilizer_le p).trans hSub)
  have hlH : lH.group ≤ l.group := CoherentLift.restrictLift_group_le l H.val.group _
  have hLift : waistLiftSide p ⊆ (translatedAxis Γ a)ᶜ := by
    intro y hy hyA
    by_cases hCusp : groupDeepCusp H y t
    · obtain ⟨c, F, hc, hyF⟩ := cusp_point_has_unit_lift H lH y t hCusp
      let c' : l.group := ⟨c.val, hlH c.property⟩
      have hLevel := lifted_simple_waist_height_le_half_inFrame Γ l b c'
        (hb.symm ▸ p.property.2.1) (hb.symm ▸ hsΓ) F hc y (hb.symm ▸ hyA)
      have hOne : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
      linarith only [hLevel, hOne, hyF]
    · have hyE : y ∈ waistRetainedLift p t := ⟨subset_closure hy, hCusp⟩
      have hyD : Metric.infDist y (MulAction.orbit (Deck H) x) < D + ε :=
        (hDist y hyE).trans_lt (lt_add_of_pos_right D hε)
      obtain ⟨w, hw, hwD⟩ := (Metric.infDist_lt_iff ⟨x, MulAction.mem_orbit_self x⟩).mp hyD
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hw
      let v := (g : PSL2)⁻¹ • y
      have hvNear : dist x v < D + ε := by
        rw [← (isometry_smul ℍ (g : PSL2)).dist_eq, show (g : PSL2) • v = y from smul_inv_smul _ _, dist_comm]
        exact hwD
      have hvR : dist UpperHalfPlane.I v ≤ R + D + ε := by
        linarith only [dist_triangle UpperHalfPlane.I x v, hxR, hvNear]
      let gΓ : Deck Γ := ⟨g.val, hSub (waistSideStabilizer_le p g.property)⟩
      have hvA : v ∈ translatedAxis Γ a := translatedAxis_smul_mem Γ a gΓ⁻¹ hyA
      have hvK : v ∈ translatedAxis K a :=
        (translatedAxis_agrees_of_fullWindow n hWindow a p.property.1 haΓ f hf P hP hTrans
          R₀ (R + D + ε) z₀ v hz hzR hvR hPointBudget).mpr hvA
      let gK : Deck K := ⟨g.val, waistSideStabilizer_le p g.property⟩
      have hyK : y ∈ translatedAxis K a := by
        have h := translatedAxis_smul_mem K a gK hvK
        change (g : PSL2) • ((g : PSL2)⁻¹ • y) ∈ translatedAxis K a at h
        rwa [smul_inv_smul] at h
      exact (connectedComponentIn_subset _ _ hy) hyK
  have hx : x ∈ waistLiftSide p := mem_connectedComponentIn p.property.2.2
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hx hLift
  · exact connectedComponentIn_mono _ (compl_subset_compl.mpr (translatedAxis_mono_group hSub a))

private theorem conjugate_isAxial (a b : PSL2) (ha : IsAxial a) : IsAxial (b * a * b⁻¹) := by
  obtain ⟨f, hf, P, hP, ht⟩ := ha
  refine ⟨fun t => b • f t, (isometry_smul ℍ b).comp hf, P, hP, fun t => ?_⟩
  simp only [mul_smul, inv_smul_smul, ht]

private theorem displacement_le_change_of_root (a : PSL2) (x : ℍ) :
    displacement a ≤ 2 * dist UpperHalfPlane.I x + dist x (a • x) := by
  change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ _
  have hIsom : dist (a • x) (a • UpperHalfPlane.I) = dist UpperHalfPlane.I x := by
    rw [(isometry_smul ℍ a).dist_eq, dist_comm]
  linarith only [dist_triangle UpperHalfPlane.I x (a • UpperHalfPlane.I),
    dist_triangle x (a • x) (a • UpperHalfPlane.I), hIsom]

private theorem truncation_threshold_le_one (t : ℝ) (ht : 0 ≤ t) :
    2 * Real.arsinh (Real.exp (-t) / 2) ≤ 1 := by
  have hExp : Real.exp (-t) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  have hh : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 2 := by
    apply Real.sinh_le_sinh.mp
    rw [Real.sinh_arsinh]
    exact (div_le_div_of_nonneg_right hExp (by norm_num)).trans
      (Real.self_le_sinh_iff.mpr (by norm_num))
  linarith only [hh]

/-- If the original and reconstructed lifts agree, the actual side
stabilizers agree as well. A newly permitted deck shift cannot send the
retained root into an omitted tail. Such a move would conjugate a short
parabolic back into the common bounded window at the root. -/
theorem waistSideGroup_eq_of_preserved_component_window
    (p q : WaistSideRoot)
    (hSub : p.val.1.1.val.group ≤ q.val.1.1.val.group)
    (hRoot : q.val.2 = p.val.2) (hComp : waistLiftSide q = waistLiftSide p)
    (n : ℕ) (hWindow : actualFullWindow p.val.1.1 n = actualFullWindow q.val.1.1 n)
    (D ε t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t) (hRootRet : ¬waistSideDeepCusp p t)
    (hShort : 2 * dist UpperHalfPlane.I p.val.2 + 1 ≤ n)
    (hBudget : 2 * dist UpperHalfPlane.I p.val.2 + (D + ε) ≤ n)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D) :
    waistSideGroup p = waistSideGroup q := by
  let K := p.val.1.1
  let Γ := q.val.1.1
  let x := p.val.2
  let C := waistLiftSide p
  let H := waistSideGroup p
  let G := waistSideGroup q
  have hH (a : PSL2) : a ∈ H.val.group ↔ a ∈ K.val.group ∧ a • x ∈ C := by
    change a ∈ waistSideStabilizer p ↔ _
    rw [mem_waistSideStabilizer_iff, clearWaistChord_iff_lift_component _ _ p.property.2.1]
    rfl
  have hG (a : PSL2) : a ∈ G.val.group ↔ a ∈ Γ.val.group ∧ a • x ∈ C := by
    change a ∈ waistSideStabilizer q ↔ _
    rw [mem_waistSideStabilizer_iff, clearWaistChord_iff_lift_component _ _ q.property.2.1]
    change (_ ∧ a • q.val.2 ∈ waistLiftSide q) ↔ _
    rw [hComp, hRoot]
  have hHG : H.val.group ≤ G.val.group := by
    intro a ha
    obtain ⟨haK, haC⟩ := (hH a).mp ha
    exact (hG a).mpr ⟨hSub haK, haC⟩
  have hShortK (a : PSL2) (ha : a ∈ Γ.val.group) (hA : displacement a ≤ n) :
      a ∈ K.val.group := by
    have hAΓ := (mem_actualFullWindow Γ n a).mpr ⟨ha, hA⟩
    rw [← hWindow] at hAΓ
    exact ((mem_actualFullWindow K n a).mp hAΓ).1
  have hRootOrbit (a : PSL2) (ha : a ∈ G.val.group) : a • x ∈ waistRetainedLift p t := by
    refine ⟨subset_closure ((hG a).mp ha).2, ?_⟩
    rintro ⟨b, hb, hne, hAx, hMove⟩
    let c := a⁻¹ * b * a
    have hcG : c ∈ G.val.group := G.val.group.mul_mem
      (G.val.group.mul_mem (G.val.group.inv_mem ha) (hHG hb)) ha
    have hCAct : c • x = a⁻¹ • (b • (a • x)) := by simp only [c, mul_smul]
    have hSame : dist x (c • x) = dist (a • x) (b • (a • x)) := by
      rw [← (isometry_smul ℍ a).dist_eq, hCAct, smul_inv_smul]
    have hcNear : dist x (c • x) < 2 * Real.arsinh (Real.exp (-t) / 2) := hSame ▸ hMove
    have hcWin : displacement c ≤ n := by
      have hc := displacement_le_change_of_root c x
      linarith only [hc, hcNear, truncation_threshold_le_one t ht, hShort]
    have hBack : a * c * a⁻¹ = b := by dsimp only [c]; group
    have hcH : c ∈ H.val.group :=
      (hH c).mpr ⟨hShortK c ((hG c).mp hcG).1 hcWin, ((hG c).mp hcG).2⟩
    have hcne : c ≠ 1 := by
      intro he
      apply hne
      rw [← hBack, he, mul_one, mul_inv_cancel]
    have hcAx : ¬IsAxial c := fun h => hAx (hBack ▸ conjugate_isAxial c a h)
    exact hRootRet ⟨c, hcH, hcne, hcAx, hcNear⟩
  have hGH : G.val.group ≤ H.val.group := by
    intro a ha
    have haNear : Metric.infDist (a • x) (MulAction.orbit (Deck H) x) < D + ε :=
      (hDist _ (hRootOrbit a ha)).trans_lt (lt_add_of_pos_right D hε)
    obtain ⟨w, hw, hwD⟩ := (Metric.infDist_lt_iff ⟨x, MulAction.mem_orbit_self x⟩).mp haNear
    obtain ⟨b, rfl⟩ := MulAction.mem_orbit_iff.mp hw
    let c := (b : PSL2)⁻¹ * a
    have hc : c ∈ Γ.val.group := Γ.val.group.mul_mem
      (Γ.val.group.inv_mem ((hG (b : PSL2)).mp (hHG b.property)).1) ((hG a).mp ha).1
    have hcNear : dist x (c • x) < D + ε := by
      rw [← (isometry_smul ℍ (b : PSL2)).dist_eq, show c • x = (b : PSL2)⁻¹ • (a • x) by
        simp only [c, mul_smul], smul_inv_smul, dist_comm]
      exact hwD
    have hcWin : displacement c ≤ n := by
      have hDel := displacement_le_change_of_root c x
      linarith only [hDel, hcNear, hBudget]
    have hcK := hShortK c hc hcWin
    have he : (b : PSL2) * c = a := by dsimp only [c]; group
    have haK : a ∈ K.val.group := he ▸ K.val.group.mul_mem ((hH (b : PSL2)).mp b.property).1 hcK
    exact (hH a).mpr ⟨haK, ((hG a).mp ha).2⟩
  apply Subtype.ext
  exact states_eq_of_groups_eq _ _ (le_antisymm hHG hGH)

/-- The exact W.1 primitive reconstruction agrees with the original
full group window at every bounded shorter cutoff. -/
theorem primitive_ball_group_fullWindow_eq
    (Γ : SurfaceGroup) (r : ℝ≥0)
    (hfin : (primitiveWindow Γ.val.group (4 * (r : ℝ) + 1)).Finite)
    (n : ℕ) (hn : (n : ℝ) ≤ 4 * (r : ℝ)) :
    actualFullWindow (generatedSurface (primitiveGoodConfiguration Γ (4 * (r : ℝ) + 1) hfin)) n =
      actualFullWindow Γ n := by
  let K := generatedSurface (primitiveGoodConfiguration Γ (4 * (r : ℝ) + 1) hfin)
  have hAtoms : (actualFullWindow K n).atoms = (actualFullWindow Γ n).atoms := by
    apply Finset.ext
    intro g
    rw [mem_actualFullWindow, mem_actualFullWindow]
    constructor
    · intro hg
      exact ⟨generated_primitive_le Γ _ hfin hg.1, hg.2⟩
    · intro hg
      exact ⟨primitive_short_recovery Γ r hfin g hg.1 (hg.2.trans hn), hg.2⟩
  exact congrArg Configuration.mk hAtoms

/-- The literal side and its full deck stabilizer are detected as soon
as every original deck in the indicated finite window is present. -/
theorem waistLiftSide_extends_of_preserved_fullWindow
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (p : WaistSideRoot)
    (hSub : p.val.1.1.val.group ≤ Γ.val.group)
    (n : ℕ) (hWindow : actualFullWindow p.val.1.1 n = actualFullWindow Γ n)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (R₀ R D ε t : ℝ) (hε : 0 < ε) (ht : 0 ≤ t)
    (hRootRet : ¬waistSideDeepCusp p t)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ s, p.val.1.2 • f s = f (s + P))
    (s : ℝ) (hs : dist UpperHalfPlane.I (f s) ≤ R₀)
    (hxR : dist UpperHalfPlane.I p.val.2 ≤ R)
    (hSmall : 2 * (R₀ + P) ≤ n) (hPoint : R₀ + (R + D + ε) + P ≤ n)
    (hShort : 2 * dist UpperHalfPlane.I p.val.2 + 1 ≤ n)
    (hOrbit : 2 * dist UpperHalfPlane.I p.val.2 + (D + ε) ≤ n)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ q : WaistSideRoot, q.val = ((Γ, p.val.1.2), p.val.2) ∧
      IsPrimitiveIn Γ.val.group q.val.1.2 ∧ hasSimpleWaistTrace Γ q.val.1.2 ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      ∀ u : ℝ, waistRetainedLift q u = waistRetainedLift p u := by
  classical
  let a := p.val.1.2
  let x := p.val.2
  have haΓ : a ∈ Γ.val.group := hSub p.property.1
  have hRad : f s ∈ axisSet a := by
    rw [axisSet_eq_range _ _ hf _ hP hTrans]
    exact mem_range_self _
  have hSimpleΓ : hasSimpleWaistTrace Γ a := (hasSimpleWaistTrace_agrees_of_fullWindow n hWindow
    a p.property.1 haΓ f hf P hP hTrans R₀ s hs hSmall).mp hSimple
  have hComp := waistLiftSide_eq_ambient_of_preserved_window p Γ hSub l hSimple n hWindow
    f hf P hP hTrans R₀ R D ε t hε ht
    (f s) hRad hs hxR hSmall hPoint hDist
  have hxΓ : x ∉ translatedAxis Γ a := by
    have hIn : x ∈ waistLiftSide p := mem_connectedComponentIn p.property.2.2
    have hX : x ∈ connectedComponentIn (translatedAxis Γ a)ᶜ x := hComp ▸ hIn
    exact connectedComponentIn_subset _ _ hX
  let q : WaistSideRoot := ⟨((Γ, a), x), haΓ, p.property.2.1, hxΓ⟩
  have hComp' : waistLiftSide q = waistLiftSide p := hComp.symm
  have hGroup := waistSideGroup_eq_of_preserved_component_window p q hSub rfl hComp' n hWindow
    D ε t hε ht hRootRet hShort hOrbit hDist
  have hpΓ : IsPrimitiveIn Γ.val.group a := by
    refine ⟨haΓ, hp.2.1, fun b hb m hm hbA => ?_⟩
    have hAct : displacement b ≤ displacement a := by
      have hBB := point_displacement_le_positive_power Γ.val.group Γ.property.2 b hb m (by omega) UpperHalfPlane.I
      change displacement b ≤ displacement (b ^ m) at hBB
      rwa [hbA] at hBB
    have hA : displacement a ≤ 2 * dist UpperHalfPlane.I (f s) + P := by
      have hAF : dist (f s) (a • f s) = P := by
        rw [hTrans, hf.dist_eq, Real.dist_eq, show s - (s + P) = -P by ring, abs_neg, abs_of_pos hP]
      exact (displacement_le_change_of_root a (f s)).trans_eq (by rw [hAF])
    have hbN : displacement b ≤ n := by linarith only [hAct, hA, hs, hSmall, hP]
    have hbK : b ∈ p.val.1.1.val.group := by
      have hbWin := (mem_actualFullWindow Γ n b).mpr ⟨hb, hbN⟩
      rw [← hWindow] at hbWin
      exact ((mem_actualFullWindow p.val.1.1 n b).mp hbWin).1
    exact hp.2.2 b hbK m hm hbA
  refine ⟨q, rfl, hpΓ, hSimpleΓ, hComp', hGroup.symm, fun u => ?_⟩
  change closure (waistLiftSide q) \ {z | groupDeepCusp (waistSideGroup q) z u} =
    closure (waistLiftSide p) \ {z | groupDeepCusp (waistSideGroup p) z u}
  rw [hComp', ← hGroup]

/-- At the literal X.1 radius, a bounded reconstructed cap recognises
the entire same side in the ambient surface. The original and recovered
side subgroups and all their standard cusp truncations agree. -/
theorem waistLiftSide_extends_at_screened_ball_radius
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (R₁ D L₀ t : ℝ) (hR : 0 ≤ R₁) (hD : 0 ≤ D) (hL : 0 ≤ L₀) (ht : 0 ≤ t)
    (r : ℝ≥0) (hRadius : (r : ℝ) = R₁ + D + L₀ + 2)
    (hfin : (primitiveWindow Γ.val.group (4 * (r : ℝ) + 1)).Finite)
    (p : WaistSideRoot)
    (hK : p.val.1.1 = generatedSurface (primitiveGoodConfiguration Γ (4 * (r : ℝ) + 1) hfin))
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hRootRet : ¬waistSideDeepCusp p t)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P) (hPL : P ≤ L₀)
    (hTrans : ∀ s, p.val.1.2 • f s = f (s + P))
    (s : ℝ) (hs : dist UpperHalfPlane.I (f s) ≤ R₁ + D)
    (hxR : dist UpperHalfPlane.I p.val.2 ≤ R₁ + D)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ q : WaistSideRoot, q.val = ((Γ, p.val.1.2), p.val.2) ∧
      IsPrimitiveIn Γ.val.group q.val.1.2 ∧ hasSimpleWaistTrace Γ q.val.1.2 ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      ∀ u : ℝ, waistRetainedLift q u = waistRetainedLift p u := by
  classical
  let n := ⌊4 * (r : ℝ)⌋₊
  have hn : (n : ℝ) ≤ 4 * (r : ℝ) := Nat.floor_le (by positivity)
  have hClose : 4 * (r : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hRadius] at hClose
  have hSub : p.val.1.1.val.group ≤ Γ.val.group := by
    rw [hK]
    exact generated_primitive_le Γ _ hfin
  have hWindow : actualFullWindow p.val.1.1 n = actualFullWindow Γ n := by
    rw [hK]
    exact primitive_ball_group_fullWindow_eq Γ r hfin n hn
  have hSmall : 2 * ((R₁ + D) + P) ≤ n := by linarith only [hClose, hR, hD, hL, hPL]
  have hPoint : (R₁ + D) + ((R₁ + D) + D + 1 / 2) + P ≤ n := by
    linarith only [hClose, hR, hD, hL, hPL]
  have hShort : 2 * dist UpperHalfPlane.I p.val.2 + 1 ≤ n := by
    linarith only [hClose, hxR, hR, hD, hL]
  have hOrbit : 2 * dist UpperHalfPlane.I p.val.2 + (D + 1 / 2) ≤ n := by
    linarith only [hClose, hxR, hR, hD, hL]
  exact waistLiftSide_extends_of_preserved_fullWindow Γ l p hSub n hWindow hSimple hp
    (R₁ + D) (R₁ + D) D (1 / 2) t (by norm_num) ht hRootRet f hf P hP hTrans s hs hxR
    hSmall hPoint hShort hOrbit hDist

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
