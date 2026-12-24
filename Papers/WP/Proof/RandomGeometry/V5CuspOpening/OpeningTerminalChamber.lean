import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningTerminalAxis
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalWallFrameSign
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives

/-! Common chamber of the original based nonroot words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree hiding Vertex
open WP.V5.Local.ClusterHulls
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable (Γ : SurfaceGroup) {n : ℕ} (a : Fin n → PSLAxis Γ)

private theorem terminal_wall_blend (L : LiftedWall Γ a) (x y : ℍ) (t : Icc (0 : ℝ) 1) :
    wallValue Γ a L (kleinSegment x y t) =
      (1 - t.val) * wallValue Γ a L x + t.val * wallValue Γ a L y := by
  dsimp only [wallValue]
  rw [klein_kleinSegment]
  have hLine : (1 - t.val) • klein x + t.val • klein y =
      AffineMap.lineMap (klein x) (klein y) t.val :=
    (AffineMap.lineMap_apply_module _ _ _).symm
  rw [hLine,ContinuousAffineMap.apply_lineMap,AffineMap.lineMap_apply_ring]

private theorem terminal_weak_side_closure (x : CutPoint Γ a) (p : ℍ)
    (h : ∀ L, 0 ≤ wallValue Γ a L x.val * wallValue Γ a L p) :
    p ∈ closure (componentRegion Γ a (ConnectedComponents.mk x)) := by
  let q := kleinSegment x.val p
  let t₁ : Icc (0 : ℝ) 1 := ⟨1,by norm_num⟩
  have hc : Continuous q := (continuous_kleinSegment x.val).comp
    (continuous_const.prodMk continuous_id)
  have he : t₁ ∈ closure (Iio t₁) := by
    have hh : (Iio t₁).Nonempty := ⟨⟨0,by norm_num⟩,show (0:ℝ) < 1 from zero_lt_one⟩
    rw [closure_Iio' hh]
    exact mem_Iic.mpr le_rfl
  have hp : p ∈ closure (q '' Iio t₁) :=
    image_closure_subset_closure_image hc ⟨t₁,he,kleinSegment_one _ _⟩
  refine closure_mono ?_ hp
  rintro _ ⟨t,ht,rfl⟩
  have ht' : t.val < 1 := ht
  have hx := (mem_cutOpen_iff_wallValue Γ a _).mp x.property
  have hh (L : LiftedWall Γ a) : 0 < wallValue Γ a L x.val * wallValue Γ a L (q t) := by
    have h₁ := mul_pos (sub_pos.mpr ht') (sq_pos_of_ne_zero (hx L))
    have h₂ := mul_nonneg t.property.1 (h L)
    unfold q
    rw [terminal_wall_blend]
    linarith only [h₁,h₂]
  have hq : q t ∈ cutOpen Γ a := (mem_cutOpen_iff_wallValue Γ a _).mpr
    fun L => right_ne_zero_of_mul (hh L).ne'
  refine ⟨hq,(component_eq_of_wallSigns Γ a x ⟨q t,hq⟩ ?_).symm⟩
  intro L
  rcases lt_or_gt_of_ne (hx L) with hn | hp
  · exact iff_of_false hn.not_gt (neg_of_mul_pos_right (hh L) hn.le).not_gt
  · exact iff_of_true hp (pos_of_mul_pos_right (hh L) hp.le)

/-- If no lifted wall separates any two orbit points and two points
avoid simultaneous incidence, the whole subgroup fixes a chamber. -/
theorem opening_fixed_chamber_of_compatible_orbit (H : Subgroup (Deck Γ)) (p : ℍ)
    (h : ∀ L : LiftedWall Γ a, ∀ g ∈ H, ∀ k ∈ H,
      0 ≤ wallValue Γ a L ((g : PSL2) • p) * wallValue Γ a L ((k : PSL2) • p))
    (u : Deck Γ) (hu : u ∈ H) (hDiff : ∀ L : LiftedWall Γ a, p ∈ L.val → (u : PSL2) • p ∉ L.val) :
    ∃ c : WP.V5.Local.CutTree.Vertex Γ a, ∀ g ∈ H, componentAction Γ a g c = c := by
  let y := (u : PSL2) • p
  let x := kleinSegment p y ⟨1/2,by norm_num⟩
  have hxy (L : LiftedWall Γ a) : wallValue Γ a L x =
      (wallValue Γ a L p + wallValue Γ a L y) / 2 := by
    unfold x
    rw [terminal_wall_blend]
    ring
  have hP (L : LiftedWall Γ a) (g : Deck Γ) (hg : g ∈ H) :
      0 ≤ wallValue Γ a L p * wallValue Γ a L ((g : PSL2) • p) := by
    simpa only [Subgroup.coe_one,one_smul] using h L 1 H.one_mem g hg
  have hNe (L : LiftedWall Γ a) : wallValue Γ a L x ≠ 0 := by
    rw [hxy]
    intro he
    have h₀ : 0 ≤ wallValue Γ a L p * wallValue Γ a L y := hP L u hu
    have hy : wallValue Γ a L y = -(wallValue Γ a L p) := by linarith only [he]
    rw [hy] at h₀
    have hz : wallValue Γ a L p = 0 := by nlinarith
    apply hDiff L ((wallValue_eq_zero_iff Γ a L _).mp hz)
    exact (wallValue_eq_zero_iff Γ a L y).mp (by rw [hy,hz,neg_zero])
  let X : CutPoint Γ a := ⟨x,(mem_cutOpen_iff_wallValue Γ a _).mpr hNe⟩
  let c : WP.V5.Local.CutTree.Vertex Γ a := ConnectedComponents.mk X
  have hClose (g : Deck Γ) (hg : g ∈ H) :
      (g : PSL2) • p ∈ closure (componentRegion Γ a c) := by
    apply terminal_weak_side_closure Γ a X
    intro L
    change 0 ≤ wallValue Γ a L x * wallValue Γ a L _
    rw [hxy,div_mul_eq_mul_div,add_mul]
    exact div_nonneg (add_nonneg (hP L g hg) (h L u hu g hg)) (by norm_num)
  refine ⟨c,fun g hg => ?_⟩
  let d := componentAction Γ a g c
  have hClose' (k : Deck Γ) (hk : k ∈ H) :
      (k : PSL2) • p ∈ closure (componentRegion Γ a d) := by
    unfold d
    rw [componentRegion_move]
    apply image_closure_subset_closure_image (continuous_const_smul (g : PSL2))
    exact ⟨_,hClose (g⁻¹*k) (H.mul_mem (H.inv_mem hg) hk),by
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,smul_inv_smul]⟩
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ a d
  let Z : CutPoint Γ a := ⟨z,hz.1⟩
  refine (show ConnectedComponents.mk Z = d from hz.2).symm.trans ?_
  apply component_eq_of_wallSigns Γ a Z X
  intro L
  have hp : p ∈ closure (componentRegion Γ a d) := by
    simpa only [Subgroup.coe_one,one_smul] using hClose' 1 H.one_mem
  have hy : y ∈ closure (componentRegion Γ a d) := hClose' u hu
  change 0 < wallValue Γ a L z ↔ 0 < wallValue Γ a L x
  rcases lt_or_gt_of_ne ((mem_cutOpen_iff_wallValue Γ a z).mp hz.1 L) with hn | hpos
  · have h₁ : wallValue Γ a L p ≤ 0 := closure_component_wallValue_nonpos Γ a L d hz hn hp
    have h₂ : wallValue Γ a L y ≤ 0 := closure_component_wallValue_nonpos Γ a L d hz hn hy
    exact iff_of_false hn.not_gt (by linarith only [h₁,h₂,hxy L])
  · have h₁ : 0 ≤ wallValue Γ a L p := closure_component_wallValue_nonneg Γ a L d hz hpos hp
    have h₂ : 0 ≤ wallValue Γ a L y := closure_component_wallValue_nonneg Γ a L d hz hpos hy
    exact iff_of_true hpos (lt_of_le_of_ne (by linarith only [h₁,h₂,hxy L]) (hNe L).symm)

open WP.Geometry.HyperbolicModel.ConvexDomain

private def terminalLevel (t : ℝ) (z : ℍ) : ℝ :=
  t * (z.re - (z.re^2 + z.im^2)) - 1

private def terminalAffine (t : ℝ) : ℂ →ᴬ[ℝ] ℝ :=
  ContinuousAffineMap.const ℝ ℂ (-t-1) + t • Complex.reCLM.toContinuousAffineMap +
    (1-t) • Complex.imCLM.toContinuousAffineMap

private theorem terminal_affine_apply (t : ℝ) (z : ℍ) :
    terminalAffine t (klein z) = 2 * terminalLevel t z / kleinDenom z := by
  change -t-1 + t * (klein z).re + (1-t) * (klein z).im = _
  have hd := kleinDenom_pos z
  dsimp only [klein,terminalLevel]
  field_simp
  unfold kleinDenom
  ring

private theorem terminal_wall_compatible (W : ℍ → ℝ) (hW : Continuous W)
    (t : ℝ) (g : PSL2) (hZ : ∀ z, W z = 0 ↔ terminalLevel t (g • z) = 0)
    (p q : ℍ) (h : 0 ≤ terminalLevel t (g • p) * terminalLevel t (g • q)) :
    0 ≤ W p * W q := by
  by_cases hp : W p = 0
  · rw [hp,zero_mul]
  by_cases hq : W q = 0
  · rw [hq,mul_zero]
  let f := terminalAffine t
  let G (z : ℍ) := W (g⁻¹ • z)
  have hc : Continuous G := hW.comp (continuous_const_smul _)
  have hz (z : ℍ) (he : G z = 0) : f (klein z) = 0 := by
    have hh := (hZ _).mp he
    rw [smul_inv_smul] at hh
    rw [show f = terminalAffine t from rfl,terminal_affine_apply,hh,mul_zero,zero_div]
  have hSame (A : Set ℍ) (hA : IsPreconnected A) (ha : ∀ z ∈ A, f (klein z) ≠ 0)
      (hp : g • p ∈ A) (hq : g • q ∈ A) : 0 ≤ W p * W q := by
    have hn (z : ℍ) (h : z ∈ A) : G z ≠ 0 := fun he => ha z h (hz z he)
    have h' := same_strict_sign hA _ hc.continuousOn hn (g • p) (g • q) hp hq
    simp only [G,inv_smul_smul] at h'
    rcases h' with h' | h'
    · exact (mul_pos h'.1 h'.2).le
    · exact (mul_pos_of_neg_of_neg h'.1 h'.2).le
  have hpq := lt_of_le_of_ne h (Ne.symm (mul_ne_zero
    (mt (hZ p).mpr hp) (mt (hZ q).mpr hq)))
  rcases lt_or_gt_of_ne (mt (hZ p).mpr hp) with hn | hp
  · have hn' := neg_of_mul_pos_right hpq hn.le
    apply hSame _ (affine_open_side_preconnected f) (fun _ hz => ne_of_lt hz)
    · exact (terminal_affine_apply _ _).trans_lt
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hn) (kleinDenom_pos _))
    · exact (terminal_affine_apply _ _).trans_lt
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hn') (kleinDenom_pos _))
  · have hp' := pos_of_mul_pos_right hpq hp.le
    have hh (z : ℍ) : (-f) (klein z) < 0 ↔ 0 < terminalLevel t z := by
      rw [ContinuousAffineMap.neg_apply,neg_neg_iff_pos]
      unfold f
      rw [terminal_affine_apply,div_pos_iff_of_pos_right (kleinDenom_pos _),
        mul_pos_iff_of_pos_left two_pos]
    apply hSame _ (affine_open_side_preconnected (-f))
    · intro z hz he
      change (-f) (klein z) < 0 at hz
      rw [ContinuousAffineMap.neg_apply,he,neg_zero] at hz
      exact (lt_irrefl _) hz
    · exact (hh _).mpr hp
    · exact (hh _).mpr hp'

open WP.V5.Local.ParabolicCut (psl_zpow_smul_axis)
open WP.V5.Local.FN WP.V5.Local.BasedCarrier WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry
open WP.V5.RootedHolonomy.PositiveFrame (project)
open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening

/-- All terminal letters except the distinguished root, with the
original based free generators. -/
def openingNonrootSubgroup {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) : Subgroup (Deck (openingOldReference R).val) :=
  ((actualFiniteShapeWordEquiv x R).toMonoidHom.comp
    (FreeGroup.map (Sum.inr : LeafNodeIndex s → LeafIndex s))).range

/-- The nonroot subgroup contains the waist. -/
theorem opening_terminal_mem_nonroot {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) :
    actualFiniteShapeWordEquiv x R (actualFiniteShapeTerminalWord s) ∈
      openingNonrootSubgroup x R := by
  refine ⟨((actualFiniteShapeTerminalOrder s).map FreeGroup.of).prod,?_⟩
  change actualFiniteShapeWordEquiv x R (FreeGroup.map Sum.inr _) = _
  rw [map_list_prod,List.map_map]
  apply congrArg (actualFiniteShapeWordEquiv x R)
  simp only [actualFiniteShapeTerminalWord,Function.comp_def,FreeGroup.map.of]

private theorem terminal_has_distinct_nonroot {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (hN : 2 ≤ s.numLeaves) :
    ∃ u ∈ openingNonrootSubgroup x R,
      u ∉ Subgroup.zpowers (actualFiniteShapeWordEquiv x R (actualFiniteShapeTerminalWord s)) := by
  let i := actualFiniteShapeRightmostTerminal s
  let e := actualFiniteShapeWordEquiv x R
  let v : FreeGroup (LeafIndex s) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hc : ∀ a : Shape, (actualFiniteShapeTerminalOrder a).length = a.numLeaves := by
    intro a
    induction a with
    | nil => rfl
    | node a l r hl hr =>
      simp only [actualFiniteShapeTerminalOrder,BinaryTree.numLeaves,List.length_append,
        List.length_map,hl,hr]
  have hv : (v (actualFiniteShapeTerminalWord s)).toAdd = s.numLeaves := by
    rw [actualFiniteShapeTerminalWord,map_list_prod,List.map_map]
    simp only [Function.comp_def,v,FreeGroup.lift_apply_of,List.map_const',List.prod_replicate,
      hc,toAdd_pow]
    simp
  refine ⟨e (FreeGroup.of (.inr i)),⟨FreeGroup.of i,?_⟩,?_⟩
  · change e (FreeGroup.map Sum.inr _) = _
    rw [FreeGroup.map.of]
  rintro ⟨m,hm⟩
  change e (actualFiniteShapeTerminalWord s) ^ m = e (FreeGroup.of (.inr i)) at hm
  rw [←map_zpow] at hm
  have he := congrArg (fun w => (v w).toAdd) (e.injective hm)
  simp only [map_zpow,toAdd_zpow,zsmul_eq_mul,Int.cast_id,hv] at he
  rw [show (v (FreeGroup.of (.inr i))).toAdd = 1 from by simp [v]] at he
  have hN' : (2:ℤ) ≤ s.numLeaves := by exact_mod_cast hN
  rcases le_or_gt m 0 with hm | hm
  · nlinarith
  · have hh : 1 ≤ m := by omega
    nlinarith

private theorem terminal_axis_shift {Δ : SurfaceGroup} (a : PSLAxis Δ) (m : ℤ) (p : ℍ) :
    (a.deck.val ^ m) • p ∈ range a.axis ↔ p ∈ range a.axis := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u + (-m : ℤ) * a.period,?_⟩
    rw [←psl_zpow_smul_axis _ _ _ a.translates,zpow_neg,hu,inv_smul_smul]
  · rintro ⟨u,rfl⟩
    exact ⟨_,(psl_zpow_smul_axis _ _ _ a.translates m u).symm⟩

private theorem terminal_nonroot_side {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (a : PSLAxis (openingOldReference R).val)
    (ha : a.deck = actualFiniteShapeWordEquiv x R (actualFiniteShapeTerminalWord s))
    {t : ℝ} (ht : 4 < t)
    (hP : project (actualFiniteWPLowerUnipotent t) ∈ (openingOldReference R).val.val.group)
    (he : (a.deck : PSL2) = project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹))
    (g : Deck (openingOldReference R).val) :
    ∃ m : ℤ, ∀ h ∈ openingNonrootSubgroup x R, ∀ k ∈ openingNonrootSubgroup x R,
      let r := (a.deck : PSL2)^m * (g : PSL2)
      0 ≤ terminalLevel t (r • ((h : PSL2) • a.axis 0)) *
        terminalLevel t (r • ((k : PSL2) • a.axis 0)) := by
  let q := (a.deck : PSL2)
  have hA : IsAxial q := WP.V5.Local.CuspLabels.axis_isAxial a
  have hR : axisSet q = range a.axis :=
    axisSet_eq_range q _ a.isometry a.period a.period_pos a.translates
  have h₀ : a.axis 0 ∈ axisSet q := hR.symm ▸ mem_range_self 0
  have hQ : q ∈ (openingOldReference R).val.val.group := a.deck.property
  change q = _ at he
  let v (m : ℤ) (h : Deck (openingOldReference R).val) :=
    terminalLevel t ((q^m * ((g*h : Deck (openingOldReference R).val) : PSL2)) • a.axis 0)
  have ht₀ (m : ℤ) (h : Deck (openingOldReference R).val) (hh : g*h ∈ Subgroup.zpowers a.deck) :
      v m h = 0 := by
    obtain ⟨n,hn⟩ := hh
    have hh' :
        (q^m * ((g*h : Deck (openingOldReference R).val) : PSL2)) • a.axis 0 ∈ axisSet q := by
      rw [←hn,Subgroup.coe_zpow,show (a.deck : PSL2) = q from rfl,←zpow_add,hR]
      exact (terminal_axis_shift a _ _).mpr (mem_range_self 0)
    rw [he] at hh'
    unfold v terminalLevel
    rw [he,sub_eq_zero]
    exact (opening_terminal_axis_level ht _).mp hh'
  have hF (h : Deck (openingOldReference R).val) (hh : h ∈ openingNonrootSubgroup x R)
      (m : ℤ) : openingTerminalFacesRoot x R (g*h) m ↔ openingTerminalFacesRoot x R g m := by
    obtain ⟨w,rfl⟩ := hh
    exact opening_terminal_faces_nonroot x R g m w
  have hVal (m : ℤ) (h : Deck (openingOldReference R).val) :
      terminalLevel t ((q^m * (g : PSL2)) • ((h : PSL2) • a.axis 0)) = v m h := by
    unfold v
    rw [Subgroup.coe_mul,←mul_assoc,mul_smul _ (h : PSL2)]
  by_cases hh : ∃ m, openingTerminalFacesRoot x R g m
  · obtain ⟨m,hm⟩ := hh
    have hNeg (h) (hh : h ∈ openingNonrootSubgroup x R) : v m h ≤ 0 := by
      by_cases hp : g*h ∈ Subgroup.zpowers a.deck
      · exact (ht₀ m h hp).le
      have hTest := opening_terminal_line_placement x R (g*h)
      rw [←ha] at hTest
      have hs := (hTest hA hp).1 m ((hF h hh m).mpr hm) _ h₀
      let z := (q^m * ((g*h : Deck (openingOldReference R).val) : PSL2)) • a.axis 0
      have hn : z.re - (z.re^2 + z.im^2) ≤ 0 := by
        change z.re ≤ 0 ∨ 1 ≤ z.re at hs
        rcases hs with h | h <;> nlinarith
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t) hn).trans
        zero_le_one)
    refine ⟨m,fun h hh k hk => ?_⟩
    dsimp only
    rw [hVal,hVal]
    exact mul_nonneg_of_nonpos_of_nonpos (hNeg h hh) (hNeg k hk)
  · have hPos (h) (hh' : h ∈ openingNonrootSubgroup x R) : 0 ≤ v 0 h := by
      by_cases hp : g*h ∈ Subgroup.zpowers a.deck
      · exact (ht₀ 0 h hp).ge
      have hTest := opening_terminal_line_placement x R (g*h)
      rw [←ha] at hTest
      have hs := (hTest hA hp).2 (fun m hf => hh ⟨m,(hF h hh' m).mp hf⟩)
      change ∀ m : ℤ, ∀ z ∈ axisSet q, let w := (q^m * ((g*h :
        Deck (openingOldReference R).val) : PSL2)) • z
        w.re^2 + w.im^2 ≤ w.re at hs
      unfold v terminalLevel
      rw [zpow_zero,one_mul,sub_nonneg]
      rw [he] at hs hA hQ h₀
      exact opening_terminal_line_inner R.cusps ht hP (g*h) hQ hA hs _ h₀
    refine ⟨0,fun h hh k hk => ?_⟩
    dsimp only
    rw [hVal,hVal]
    exact mul_nonneg (hPos h hh) (hPos k hk)

private theorem terminal_wall_zero {Δ : SurfaceGroup} (a : PSLAxis Δ)
    {t : ℝ} (ht : 4 < t)
    (he : (a.deck : PSL2) = project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹))
    (d : Deck Δ) (m : ℤ) (z : ℍ) :
    let b : Fin 1 → PSLAxis Δ := fun _ => a
    wallValue Δ b (orderedLiftedWall Δ b 0 d) z = 0 ↔
      terminalLevel t (((a.deck : PSL2)^m * (d⁻¹ : Deck Δ).val) • z) = 0 := by
  intro b
  rw [wallValue_eq_zero_iff,terminalLevel,sub_eq_zero,←opening_terminal_axis_level ht,←he,
    axisSet_eq_range _ _ a.isometry a.period a.period_pos a.translates,mul_smul,
    terminal_axis_shift]
  change z ∈ (fun u : ℍ => (d : PSL2) • u) '' range a.axis ↔
    (d : PSL2)⁻¹ • z ∈ range a.axis
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [inv_smul_smul]
  · exact fun hz => ⟨_,hz,smul_inv_smul _ _⟩

set_option maxHeartbeats 1300000 in
-- Membership uses the same labelled based lifts for every deck translate.
/-- The nonroot subgroup fixes one chamber of the genuine terminal cut. -/
theorem opening_nonroot_fixed_chamber {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (hN : 2 ≤ s.numLeaves)
    (a : PSLAxis (openingOldReference R.val).val)
    (ha : a.deck = actualFiniteShapeWordEquiv x R.val (actualFiniteShapeTerminalWord s))
    (hSimple : InjOn (projection (openingOldReference R.val).val ∘ a.axis) (Ico 0 a.period)) :
    let Δ := (openingOldReference R.val).val
    let b : Fin 1 → PSLAxis Δ := fun _ => a
    ∃ c : WP.V5.Local.CutTree.Vertex Δ b, ∀ g ∈ openingNonrootSubgroup x R.val,
      componentAction Δ b g c = c := by
  intro Δ b
  let Q := finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩
  let t := finiteOriginScale ⟨s, x⟩ * Q 1 0 ^ 2
  obtain ⟨ht,hWidth⟩ := opening_ordered_terminal_width x hx R hN
  change 4 < t at ht
  have he : (a.deck : PSL2) = project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹) := by
    rw [ha]
    exact (opening_ordered_terminal_fixed x R.val 0 le_rfl).symm.trans (hWidth 0 le_rfl)
  have hP : project (actualFiniteWPLowerUnipotent t) ∈ Δ.val.group := by
    have hT : project leafTranslationSL ∈ Δ.val.group := by
      let j : LeafIndex s := .inl ()
      have hh := actual_finite_shape_relative_word_projects s x hx R.val (FreeGroup.of j)
      unfold j at hh
      rw [actual_finite_shape_relative_root_sl] at hh
      rw [hh]
      exact Subtype.property _
    have h := Δ.val.group.mul_mem a.deck.property hT
    rw [he,←map_mul,inv_mul_cancel_right] at h
    exact h
  have hs : IsSimpleCut Δ b :=
    ⟨fun _ => hSimple,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  obtain ⟨u,hu,hne⟩ := terminal_has_distinct_nonroot x R.val hN
  rw [←ha] at hne
  refine opening_fixed_chamber_of_compatible_orbit Δ b _ (a.axis 0) ?_ u hu ?_
  · rintro ⟨_,i,d,rfl⟩ h hh k hk
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨m,hm⟩ := terminal_nonroot_side x R.val a ha ht hP he d⁻¹
    exact terminal_wall_compatible _ (wallValue_continuous Δ b (orderedLiftedWall Δ b 0 d))
      t _ (terminal_wall_zero a ht he d m) _ _ (hm h hh k hk)
  · intro L hp hq
    have heq (d : Deck Δ) (hd : (d : PSL2) • a.axis 0 ∈ L.val) : orderedLiftedWall Δ b 0 d = L := by
      by_contra h
      exact Set.disjoint_left.mp (native_lifted_walls_disjoint Δ b hs h)
        ⟨a.axis 0,mem_range_self 0,rfl⟩ hd
    have hp₁ : ((1 : Deck Δ) : PSL2) • a.axis 0 ∈ L.val := by simpa using hp
    have h := (orderedLiftedWall_eq_same_label_iff Δ b 0 u 1).mp
      ((heq u hq).trans (heq 1 hp₁).symm)
    rw [inv_one,one_mul] at h
    exact hne h

end WP.V5.Brownian.BC.FiniteForestGeometry
