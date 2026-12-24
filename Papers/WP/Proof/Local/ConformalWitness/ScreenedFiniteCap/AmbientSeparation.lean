import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedBallProjection
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea

/-! The original surface cannot rejoin the two sides of a separating
screened cap present in the smaller ball group. The necessary possible
boundary identifications remain in the same finite window. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

open Set Metric Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise NNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.Factorial WP.V5.Local.WindowGroup WP.V5.Local.AxisIntersection WP.V5.Stage1
open WP.V5.Local.BallBorel WP.V5.Local.Statements

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

private theorem translatedAxis_smul_of_mem (Γ : SurfaceGroup) (a : PSL2) (g : Deck Γ)
    {z : ℍ} (hz : z ∈ translatedAxis Γ a) : (g : PSL2) • z ∈ translatedAxis Γ a := by
  obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨g * b, w, hw, by simp only [Subgroup.coe_mul, mul_smul]⟩

private theorem ambient_projection_mem_axisSet_iff (Γ : SurfaceGroup) (a : PSL2) (z : ℍ) :
    projection Γ z ∈ projection Γ '' axisSet a ↔ z ∈ translatedAxis Γ a := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨g, hg⟩ := (projection_eq_iff Γ w z).mp he
    exact mem_iUnion.mpr ⟨g, w, hw, hg⟩
  · intro hz
    obtain ⟨g, w, hw, rfl⟩ := mem_iUnion.mp hz
    exact ⟨w, hw, (projection_smul Γ g w).symm⟩

private theorem waistLiftSide_mem_of_side_smul (p : WaistSideRoot) (g : Deck (waistSideGroup p))
    {z : ℍ} (hz : z ∈ waistLiftSide p) : (g : PSL2) • z ∈ waistLiftSide p := by
  obtain ⟨b, hb, he⟩ : (g : PSL2) ∈ waistSideStabilizer p := g.property
  have hB : b • waistLiftSide p = waistLiftSide p := hb
  rw [← he, ← hB]
  exact ⟨z, hz, rfl⟩

/-- Actual points of standard cusp tails stay at least log 2 away from
every original waist lift, even when the normalized cusp belongs to
the specified smaller side group. -/
theorem standard_cusp_waist_distance_lower
    (p : WaistSideRoot) (Γ : SurfaceGroup) (hSub : p.val.1.1.val.group ≤ Γ.val.group)
    (l : SL2Lift (Deck Γ)) (hSimple : hasSimpleWaistTrace Γ p.val.1.2)
    (t : ℝ) (ht : 0 ≤ t) (u z : ℍ)
    (hu : u ∈ translatedAxis Γ p.val.1.2) (hz : groupDeepCusp (waistSideGroup p) z t) :
    Real.log 2 ≤ dist z u := by
  let H := waistSideGroup p
  let a := p.val.1.2
  let b := l.equivalence.symm (⟨a, hSub p.property.1⟩ : Deck Γ)
  have hb : (l.equivalence b : PSL2) = a := by simp only [b, MulEquiv.apply_symm_apply]
  let lH := CoherentLift.restrictLift l H.val.group ((waistSideStabilizer_le p).trans hSub)
  have hlH : lH.group ≤ l.group := CoherentLift.restrictLift_group_le l H.val.group _
  obtain ⟨c, F, hc, hzF⟩ := cusp_point_has_unit_lift H lH z t hz
  let c' : l.group := ⟨c.val, hlH c.property⟩
  have hLevel := lifted_simple_waist_height_le_half_inFrame Γ l b c'
    (hb.symm ▸ p.property.2.1) (hb.symm ▸ hSimple) F hc u (hb.symm ▸ hu)
  have hOne : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
  have hLogZ : 0 ≤ Real.log (F⁻¹ • z).im := Real.log_nonneg (hOne.trans hzF.le)
  have hLogU : Real.log (F⁻¹ • u).im ≤ -Real.log 2 := by
    have hi := Real.log_le_log (F⁻¹ • u).im_pos hLevel
    rwa [show (1 : ℝ) / 2 = 2⁻¹ by norm_num, Real.log_inv] at hi
  have hDist := UpperHalfPlane.dist_log_im_le (F⁻¹ • z) (F⁻¹ • u)
  rw [(isometry_smul ℍ F⁻¹).dist_eq, Real.dist_eq] at hDist
  linarith only [hDist, le_abs_self (Real.log (F⁻¹ • z).im - Real.log (F⁻¹ • u).im), hLogU, hLogZ]

/-- The matching ambient lift is separating when the bounded cap was
separating in the reconstructed subgroup. A possible rejoining would
occur through one of finitely many actual deck maps of that subgroup,
where the exact original closed-side fibres rule it out. -/
theorem screened_cap_separates_in_ambient
    (p : WaistSideRoot) (Γ : SurfaceGroup) (hSub : p.val.1.1.val.group ≤ Γ.val.group)
    (l : SL2Lift (Deck Γ)) (lK : SL2Lift (Deck p.val.1.1))
    (hpK : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hpΓ : IsPrimitiveIn Γ.val.group p.val.1.2)
    (hsK : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hsΓ : hasSimpleWaistTrace Γ p.val.1.2)
    (hComp : waistLiftSide p = connectedComponentIn (translatedAxis Γ p.val.1.2)ᶜ p.val.2)
    (y : SLOrbit lK.group) (hy : y ∉ slProjection lK.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection lK.group '' axisSet p.val.1.2)ᶜ
        (slProjection lK.group p.val.2) ≠
      connectedComponentIn (slProjection lK.group '' axisSet p.val.1.2)ᶜ y)
    (n : ℕ) (hWindow : actualFullWindow p.val.1.1 n = actualFullWindow Γ n)
    (D ε t δ : ℝ) (hε : 0 < ε) (ht : 0 ≤ t) (hδ : 0 < δ) (hLog : δ ≤ Real.log 2)
    (u : ℍ) (hu : u ∈ frontier (closure (waistLiftSide p)))
    (huA : u ∈ translatedAxis Γ p.val.1.2)
    (hBudget : dist UpperHalfPlane.I u + δ + (dist UpperHalfPlane.I p.val.2 + (D + ε)) ≤ n)
    (hDist : ∀ v ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) v) (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ v : OrbitSurface Γ, v ∉ projection Γ '' axisSet p.val.1.2 ∧
      waistOpenSide Γ p.val.1.2 p.val.2 ≠ connectedComponentIn (projection Γ '' axisSet p.val.1.2)ᶜ v := by
  classical
  let K := p.val.1.1
  let H := waistSideGroup p
  let a := p.val.1.2
  let x := p.val.2
  let C := waistLiftSide p
  let W := ball u δ ∩ (closure C)ᶜ ∩ (translatedAxis Γ a)ᶜ
  let I := {d : PSL2 // d ∈ (actualFullWindow K n).atoms ∧ d ∉ H.val.group}
  have hI : {d : PSL2 | d ∈ (actualFullWindow K n).atoms ∧ d ∉ H.val.group}.Finite :=
    (actualFullWindow K n).atoms.finite_toSet.subset (fun _ h => h.1)
  let : Finite I := hI.to_subtype
  let M := ⋃ d : I, (fun z : ℍ => (d.val : PSL2) • z) '' closure C
  have hM : IsClosed M := isClosed_iUnion_of_finite fun d =>
    (Homeomorph.smul (d.val : PSL2)).isClosedMap _ isClosed_closure
  have huC : u ∈ closure C := by
    have hCl : IsClosed (closure C) := isClosed_closure
    exact hCl.frontier_subset hu
  have huW : u ∈ closure W := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨V, hVU, hVO, huV⟩ := _root_.mem_nhds_iff.mp hU
    have huOut : u ∈ closure (closure C)ᶜ := by
      rw [closure_compl]
      exact hu.2
    obtain ⟨w, hwB, hwO⟩ := mem_closure_iff.mp huOut (ball u δ ∩ V)
      (isOpen_ball.inter hVO) ⟨mem_ball_self hδ, huV⟩
    let N := (ball u δ ∩ V) ∩ (closure C)ᶜ
    have hN : IsOpen N := (isOpen_ball.inter hVO).inter isClosed_closure.isOpen_compl
    have hNne : N.Nonempty := ⟨w, hwB, hwO⟩
    have hNull := native_simple_waist_lifts_volume_zero Γ l a hpΓ p.property.2.1 hsΓ
    have hNot : ¬N ⊆ translatedAxis Γ a := fun h =>
      (hN.measure_pos volume hNne).ne' (measure_mono_null h hNull)
    obtain ⟨v, hvN, hvA⟩ := not_subset.mp hNot
    exact ⟨v, hVU hvN.1.2, ⟨⟨hvN.1.1, hvN.2⟩, hvA⟩⟩
  by_contra! hNo
  have hWM : W ⊆ M := by
    intro v hv
    have hProj : projection Γ v ∉ projection Γ '' axisSet a :=
      fun h => hv.2 ((ambient_projection_mem_axisSet_iff Γ a v).mp h)
    have hSame := hNo (projection Γ v) hProj
    have hC : projection Γ v ∈ waistOpenSide Γ a x := hSame.symm ▸ mem_connectedComponentIn hProj
    obtain ⟨g, hg, hChord⟩ := (sameWaistSide_iff_native_component Γ l a (hSub p.property.1)
      p.property.2.1 x v).mpr hC
    let gΓ : Deck Γ := ⟨g, hg⟩
    let w := g • v
    have hwC : w ∈ C := by
      change w ∈ waistLiftSide p
      rw [hComp]
      exact (clearWaistChord_iff_lift_component Γ a p.property.2.1 x (g • v)).mp hChord
    have hwR : w ∈ waistRetainedLift p t := by
      refine ⟨subset_closure hwC, ?_⟩
      intro hwDeep
      have huG : (g : PSL2) • u ∈ translatedAxis Γ a := translatedAxis_smul_of_mem Γ a gΓ huA
      have hL := standard_cusp_waist_distance_lower p Γ hSub l hsΓ t ht (g • u) w huG hwDeep
      change Real.log 2 ≤ dist (g • v) (g • u) at hL
      rw [(isometry_smul ℍ g).dist_eq] at hL
      exact (mem_ball.mp hv.1.1).not_ge (hLog.trans hL)
    obtain ⟨b, hb⟩ := point_has_bounded_side_translate p D ε hε w (hDist w hwR)
    let z := (b : PSL2) • w
    let d := g⁻¹ * (b : PSL2)⁻¹
    have hdAct : d • z = v := by simp only [d, z, w, mul_smul, inv_smul_smul]
    have hdΓ : d ∈ Γ.val.group := Γ.val.group.mul_mem (Γ.val.group.inv_mem hg)
      (Γ.val.group.inv_mem (hSub (waistSideStabilizer_le p b.property)))
    have hdNear : displacement d ≤ n := by
      have hPair : dist (d • z) (d • UpperHalfPlane.I) = dist UpperHalfPlane.I z := by
        rw [(isometry_smul ℍ d).dist_eq, dist_comm]
      rw [hdAct] at hPair
      have hvNear := dist_triangle UpperHalfPlane.I u v
      have huv : dist u v < δ := by rw [dist_comm]; exact hv.1.1
      change dist UpperHalfPlane.I (d • UpperHalfPlane.I) ≤ n
      linarith only [dist_triangle UpperHalfPlane.I v (d • UpperHalfPlane.I), hPair,
        hvNear, huv, hb, hBudget]
    have hdWindow := (mem_actualFullWindow Γ n d).mpr ⟨hdΓ, hdNear⟩
    rw [← hWindow] at hdWindow
    have hzSide : z ∈ C := waistLiftSide_mem_of_side_smul p b hwC
    have hdH : d ∉ H.val.group := fun h =>
      hv.1.2 (subset_closure (hdAct ▸ waistLiftSide_mem_of_side_smul p (⟨d, h⟩ : Deck H) hzSide))
    exact mem_iUnion.mpr ⟨⟨d, hdWindow, hdH⟩, z, subset_closure hzSide, hdAct⟩
  have huM : u ∈ M := closure_minimal hWM hM huW
  obtain ⟨d, z, hz, hdu⟩ := mem_iUnion.mp huM
  have hdK : d.val ∈ K.val.group := ((mem_actualFullWindow K n _).mp d.property.1).1
  have hProj : projection K z = projection K u :=
    (projection_eq_iff K z u).mpr ⟨⟨d.val, hdK⟩, hdu⟩
  obtain ⟨b, hb⟩ := native_separating_waist_closed_projection_fiber p lK hpK hsK y hy hSep z u hz huC hProj
  let bK : Deck K := ⟨b.val, waistSideStabilizer_le p b.property⟩
  let dK : Deck K := ⟨d.val, hdK⟩
  let := CoherentLift.native_free_of_torsionFree (Deck K) K.property.2
  have hD : bK = dK := IsCancelSMul.right_cancel _ _ z (hb.trans hdu.symm)
  exact d.property.2 (congrArg Subtype.val hD ▸ b.property)

/-- A primitive-ball candidate cap with an actual attached waist is
the original separating cap at the exact screened radius. Its complete
intrinsic side and every standard truncation are retained. -/
theorem separating_cap_extends_at_screened_ball_radius
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (R₁ D L₀ t : ℝ) (hR : 0 ≤ R₁) (hD : 0 ≤ D) (hL : 0 ≤ L₀) (ht : 0 ≤ t)
    (r : ℝ≥0) (hRadius : (r : ℝ) = R₁ + D + L₀ + 2)
    (hfin : (primitiveWindow Γ.val.group (4 * (r : ℝ) + 1)).Finite)
    (p : WaistSideRoot)
    (hK : p.val.1.1 = generatedSurface (primitiveGoodConfiguration Γ (4 * (r : ℝ) + 1) hfin))
    (lK : SL2Lift (Deck p.val.1.1))
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hRootRet : ¬waistSideDeepCusp p t)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P) (hPL : P ≤ L₀)
    (hTrans : ∀ s, p.val.1.2 • f s = f (s + P))
    (s : ℝ) (hs : dist UpperHalfPlane.I (f s) ≤ R₁ + D)
    (hAttached : f s ∈ frontier (closure (waistLiftSide p)))
    (hxR : dist UpperHalfPlane.I p.val.2 ≤ R₁ + D)
    (y : SLOrbit lK.group) (hy : y ∉ slProjection lK.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection lK.group '' axisSet p.val.1.2)ᶜ
        (slProjection lK.group p.val.2) ≠
      connectedComponentIn (slProjection lK.group '' axisSet p.val.1.2)ᶜ y)
    (hDist : ∀ z ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) z) (projection (waistSideGroup p) p.val.2) ≤ D) :
    ∃ q : WaistSideRoot, q.val = ((Γ, p.val.1.2), p.val.2) ∧
      IsPrimitiveIn Γ.val.group q.val.1.2 ∧ hasSimpleWaistTrace Γ q.val.1.2 ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      (∀ u : ℝ, waistRetainedLift q u = waistRetainedLift p u) ∧
      ∃ v : OrbitSurface Γ, v ∉ projection Γ '' axisSet q.val.1.2 ∧
        waistOpenSide Γ q.val.1.2 q.val.2 ≠ connectedComponentIn (projection Γ '' axisSet q.val.1.2)ᶜ v := by
  obtain ⟨q, hq, hpΓ, hsΓ, hComp, hGroup, hRet⟩ := waistLiftSide_extends_at_screened_ball_radius
    Γ l R₁ D L₀ t hR hD hL ht r hRadius hfin p hK hSimple hp hRootRet
    f hf P hP hPL hTrans s hs hxR hDist
  refine ⟨q, hq, hpΓ, hsΓ, hComp, hGroup, hRet, ?_⟩
  simp only [hq]
  rw [hq] at hpΓ hsΓ
  have hComp' : waistLiftSide p =
      connectedComponentIn (translatedAxis Γ p.val.1.2)ᶜ p.val.2 := by
    change connectedComponentIn (translatedAxis q.val.1.1 q.val.1.2)ᶜ q.val.2 = waistLiftSide p at hComp
    simpa only [hq] using hComp.symm
  let n := ⌊4 * (r : ℝ)⌋₊
  have hn : (n : ℝ) ≤ 4 * (r : ℝ) := Nat.floor_le (by positivity)
  have hn' : 4 * (r : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hRadius] at hn'
  have hSub : p.val.1.1.val.group ≤ Γ.val.group := by
    rw [hK]
    exact generated_primitive_le Γ _ hfin
  have hWin : actualFullWindow p.val.1.1 n = actualFullWindow Γ n := by
    rw [hK]
    exact primitive_ball_group_fullWindow_eq Γ r hfin n hn
  have hz : f s ∈ translatedAxis Γ p.val.1.2 :=
    mem_iUnion.mpr ⟨1, f s, by rw [axisSet_eq_range _ _ hf _ hP hTrans]; exact mem_range_self _,
      by simp only [Subgroup.coe_one, one_smul]⟩
  let δ := min 1 (Real.log 2)
  have hδ : 0 < δ := lt_min (by norm_num) (Real.log_pos (by norm_num))
  have hBudget : dist UpperHalfPlane.I (f s) + δ + (dist UpperHalfPlane.I p.val.2 + (D + 1 / 2)) ≤ n := by
    linarith only [hs, hxR, min_le_left (1 : ℝ) (Real.log 2), hn', hR, hD, hL]
  exact screened_cap_separates_in_ambient p Γ hSub l lK hp hpΓ hSimple hsΓ hComp'
    y hy hSep n hWin D (1 / 2) t δ (by norm_num) ht hδ (min_le_right _ _) (f s) hAttached
    hz hBudget hDist

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
