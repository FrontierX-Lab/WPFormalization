import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ClosedSideProjection
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PrimitiveBallSubgroup
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount
import Papers.WP.Proof.Geometry.CoherentSL.Restriction

/-! The reconstructed ball subgroup contains the literal attached waist
and recovers the same complete separating cap in the original plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise NNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.AxisIntersection WP.V5.Local.Statements WP.V5.Local.BallBorel
open WP.V5.Stage1 WP.V5.Stage1.FermiCollar WP.V5.Local.WindowGroup
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "slProjection_eq_iff" => WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff
local notation "slProjection_smul" => WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul

private theorem native_translatedAxis_eq_preimage_SL (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) :
    translatedAxis Γ a =
      slProjection l.group ⁻¹' (slProjection l.group '' axisSet a) := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, w, hw, he⟩ := mem_iUnion.mp hz
    let d := l.equivalence.symm b
    have hb : (b : PSL2) • w = (d : SL(2, ℝ)) • w := by
      simpa only [d, MulEquiv.apply_symm_apply] using CoherentLift.lift_action (Deck Γ) l d w
    have hd : d • w = z := hb.symm ▸ he
    exact ⟨w, hw, (slProjection_eq_iff _ _ _).mpr ⟨d, hd⟩⟩
  · intro hz
    obtain ⟨w, hw, he⟩ := hz
    obtain ⟨d, hd⟩ := (slProjection_eq_iff _ _ _).mp he
    exact mem_iUnion.mpr ⟨l.equivalence d, w, hw,
      (CoherentLift.lift_action (Deck Γ) l d w).trans hd⟩

theorem exists_SL_class_of_native_simple_waist (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (a : PSL2)
    (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a) (hs : hasSimpleWaistTrace Γ a) :
    ∃ c : Classes.Primitive l.group,
      Classes.trace l.group c = slProjection l.group '' axisSet a ∧
      InjOn (slProjection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) ∧ Classes.length l.group c = pslWaistLength a ∧
      cuspConjugate Γ a (l.equivalence ((deckEquiv l.group).symm
        (Classes.representative l.group c).deck) : PSL2) := by
  let b := l.equivalence.symm (⟨a, hp.1⟩ : Deck Γ)
  have hB : (l.equivalence b : PSL2) = a := by simp only [b, MulEquiv.apply_symm_apply]
  have hHyper : 2 < |Matrix.trace (b : SL(2, ℝ)).val| := by
    have ha' := (l.projects b).trans hB
    exact (isAxial_mk_iff _).mp (ha' ▸ ha)
  have hpB : IsPrimitiveIn Γ.val.group (l.equivalence b : PSL2) := hB ▸ hp
  let u := primitiveAxis l.group b hHyper ((CoherentLift.primitiveIn_iff (Deck Γ) l b).mp hpB).2
  let c := Classes.classOf l.group u
  have ht (t : ℝ) : a • u.axis t = u.axis (t + u.period) := by
    rw [← hB, CoherentLift.lift_action]
    exact hyperbolicAxis_translates _ _ _
  have hr : axisSet a = range u.axis := axisSet_eq_range _ _ u.isometry _ u.period_pos ht
  have hOrig := (hasSimpleWaistTrace_iff_proj_injective Γ a hp.1 u.axis u.isometry
    u.period u.period_pos ht).mp hs
  have hInj : InjOn (slProjection l.group ∘ u.axis) (Ico 0 u.period) := by
    intro x hx y hy he
    obtain ⟨d, hd⟩ := (slProjection_eq_iff _ _ _).mp he
    apply hOrig hx hy
    exact (projection_eq_iff Γ _ _).mpr
      ⟨l.equivalence d, (CoherentLift.lift_action (Deck Γ) l d _).trans hd⟩
  refine ⟨c, (Classes.trace_classOf l.group u).trans (congrArg (fun S => slProjection l.group '' S) hr.symm),
    ?_, ?_, ?_⟩
  · apply primitiveClass_simple_representative l.group c (primitiveLoop l.group u)
      (primitiveLoop_simple_of_period_inj l.group u hInj)
    exact (primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mpr
      (Classes.class_representative l.group c)
  · exact (Classes.length_classOf l.group u).trans
      (pslWaistLength_eq_period a u.axis u.isometry u.period u.period_pos ht).symm
  · let e := (deckEquiv l.group).symm.trans l.equivalence
    have he : (e u.deck : PSL2) = a := by
      change (l.equivalence ((deckEquiv l.group).symm (deckEquiv l.group b)) : PSL2) = a
      rw [MulEquiv.symm_apply_apply, hB]
    have hR := (Classes.class_eq_iff l.group u (Classes.representative l.group c)).mp
      (Classes.class_representative l.group c).symm
    obtain ⟨d, hd | hd⟩ := hR
    · exact ⟨(e d : PSL2), (e d).property, Or.inl (by
        change (e (Classes.representative l.group c).deck : PSL2) = _
        simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, he] using
          congrArg (fun g => (e g : PSL2)) hd)⟩
    · exact ⟨(e d : PSL2), (e d).property, Or.inr (by
        change (e (Classes.representative l.group c).deck : PSL2) = _
        simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, he] using
          congrArg (fun g => (e g : PSL2)) hd)⟩

private theorem waistSideGroup_eq_of_lift_eq (p q : WaistSideRoot)
    (hSub : q.val.1.1.val.group ≤ p.val.1.1.val.group)
    (hContained : (waistSideGroup p).val.group ≤ q.val.1.1.val.group)
    (hRoot : p.val.2 = q.val.2) (hComponents : waistLiftSide p = waistLiftSide q) :
    waistSideGroup p = waistSideGroup q := by
  apply Subtype.ext
  apply states_eq_of_groups_eq
  ext a
  have hSide (r : WaistSideRoot) : a ∈ (waistSideGroup r).val.group ↔
      a ∈ r.val.1.1.val.group ∧ a • r.val.2 ∈ waistLiftSide r := by
    change a ∈ waistSideStabilizer r ↔ _
    rw [mem_waistSideStabilizer_iff, clearWaistChord_iff_lift_component _ _ r.property.2.1]
    rfl
  constructor
  · intro h
    exact (hSide q).mpr ⟨hContained h, by
      rw [← hRoot, ← hComponents]
      exact ((hSide p).mp h).2⟩
  · intro h
    obtain ⟨ha, hs⟩ := (hSide q).mp h
    exact (hSide p).mpr ⟨hSub ha, by rwa [hRoot, hComponents]⟩

/-- The smaller subgroup, once it contains this same side's stabilizer,
recovers a true attached waist and the literal complete source lift.
The cusp group and the entire retained set are consequently the same. -/
theorem native_separating_waist_reconstructed_in_subgroup_with_class
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (y : SLOrbit l.group) (hy : y ∉ slProjection l.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y)
    (K : SurfaceGroup) (hK : K.val.group ≤ p.val.1.1.val.group)
    (hGK : (waistSideGroup p).val.group ≤ K.val.group) :
    ∃ q : WaistSideRoot, q.val.1.1 = K ∧ q.val.2 = p.val.2 ∧
      IsPrimitiveIn p.val.1.1.val.group q.val.1.2 ∧ IsPrimitiveIn K.val.group q.val.1.2 ∧
      hasSimpleWaistTrace K q.val.1.2 ∧ pslWaistLength q.val.1.2 = pslWaistLength p.val.1.2 ∧
      translatedAxis p.val.1.1 q.val.1.2 = translatedAxis p.val.1.1 p.val.1.2 ∧
      axisSet q.val.1.2 ⊆ frontier (closure (waistLiftSide p)) ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      (∀ t : ℝ, waistRetainedLift q t = waistRetainedLift p t) ∧
      cuspConjugate p.val.1.1 p.val.1.2 q.val.1.2 := by
  classical
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let Δ := l.group
  let π := slProjection Δ
  let : DiscreteTopology Δ := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul Δ ℍ := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨c, hTrace, hs, hLen, hClass⟩ :=
    exists_SL_class_of_native_simple_waist Γ l a hp p.property.2.1 hSimple
  let F : Finset (Classes.Primitive Δ) := {c}
  have hCut : cutTrace Δ F = Classes.trace Δ c := by ext z; simp [F, cutTrace]
  have hUp : upstairsCut Δ F = translatedAxis Γ a := by
    rw [upstairsCut, hCut, hTrace, ← native_translatedAxis_eq_preimage_SL Γ l a]
  have hX : x ∈ cutOpen Δ F := by
    change x ∉ upstairsCut Δ F
    rw [hUp]
    exact p.property.2.2
  have hXS : π x ∉ Classes.trace Δ c := by
    rw [hTrace]
    intro h
    exact p.property.2.2 ((native_translatedAxis_eq_preimage_SL Γ l a).symm ▸ h)
  have hyC : y ∉ Classes.trace Δ c := by rw [hTrace]; exact hy
  have hSepC : connectedComponentIn (Classes.trace Δ c)ᶜ (π x) ≠
      connectedComponentIn (Classes.trace Δ c)ᶜ y := by rw [hTrace]; exact hSep
  have hsF (u : Classes.Primitive Δ) (hu : u ∈ F) :
      InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)) := by
    have h : u = c := Finset.mem_singleton.mp hu
    exact h.symm ▸ hs
  have hdF (u : Classes.Primitive Δ) (hu : u ∈ F) (v : Classes.Primitive Δ) (hv : v ∈ F)
      (hne : u ≠ v) : Disjoint (Classes.trace Δ u) (Classes.trace Δ v) :=
    (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim
  have hSide : cutComponent Δ F x = waistLiftSide p := by
    change connectedComponentIn (upstairsCut Δ F)ᶜ x = connectedComponentIn (translatedAxis Γ a)ᶜ x
    rw [hUp]
  have hFront : (frontier (pieceDomain Δ F x)).Nonempty := by
    let := planeCoordinates.symm.pathConnectedSpace
    rw [nonempty_frontier_iff]
    constructor
    · exact ⟨x, subset_closure (mem_cutComponent Δ F x hX)⟩
    · rintro hUniv
      have hA := pieceDomain_interior_eq_component Δ F x hX
      rw [hUniv, interior_univ] at hA
      let w := (Classes.representative Δ c).axis 0
      have hw : w ∈ cutComponent Δ F x := hA ▸ mem_univ w
      have hCutW : w ∈ upstairsCut Δ F := ⟨c, by simp [F], w, mem_range_self 0, rfl⟩
      exact (cutComponent_subset Δ F x hw) hCutW
  obtain ⟨w, hw⟩ := hFront
  obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset
    (pieceDomain_frontier_subset_cut Δ F x hX hw))
  obtain ⟨⟨u, hu, b, rfl⟩, hwL⟩ := mem_iUnion.mp hL
  have he : u = c := Finset.mem_singleton.mp hu
  subst u
  have hB : axisLift Δ c b ⊆ frontier (pieceDomain Δ F x) :=
    cut_lift_whole_frontier Δ F hsF hdF x hX c (by simp [F]) b w hwL hw
  let u := Classes.representative Δ c
  let v := (deckEquiv Δ).symm u.deck
  let d := b * v * b⁻¹
  let a₀ : PSL2 := l.equivalence d
  let f := fun t : ℝ => (b : SL(2, ℝ)) • u.axis t
  have hf : Isometry f := (isometry_smul ℍ (b : SL(2, ℝ))).comp u.isometry
  have hDeck : u.deck = deckEquiv Δ v := ((deckEquiv Δ).apply_symm_apply u.deck).symm
  have ht (t : ℝ) : a₀ • f t = f (t + u.period) := by
    have hMove := u.translates t
    rw [hDeck, deckEquiv_apply] at hMove
    change (l.equivalence d : PSL2) • ((b : SL(2, ℝ)) • u.axis t) = _
    rw [CoherentLift.lift_action]
    simp only [d, f, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul, hMove]
  have hAx : IsAxial a₀ := ⟨f, hf, u.period, u.period_pos, ht⟩
  have hAxis : axisSet a₀ = axisLift Δ c b := by
    rw [axisSet_eq_range _ f hf _ u.period_pos ht]
    exact range_comp (fun z : ℍ => (b : SL(2, ℝ)) • z) u.axis
  have hdStab : d ∈ pieceStabilizer Δ F x := by
    apply boundary_line_stabilizer_mem_pieceStabilizer Δ F hsF hdF x hX c (by simp [F]) b d hB
    intro t
    rw [← axisLift_eq_normalized, ← hAxis, axisSet_eq_range _ f hf _ u.period_pos ht]
    have hIn : conjugateAxis (liftFrame Δ c b) t ∈ range f := by
      rw [← axisSet_eq_range _ f hf _ u.period_pos ht, hAxis, axisLift_eq_normalized]
      exact mem_range_self _
    obtain ⟨s, hs'⟩ := hIn
    rw [← hs', ← CoherentLift.lift_action (Deck Γ) l d, ht]
    exact mem_range_self _
  have hStab (g : Δ) (hg : g ∈ pieceStabilizer Δ F x) :
      (l.equivalence g : PSL2) ∈ (waistSideGroup p).val.group := by
    apply (mem_waistSideStabilizer_iff p _).mpr
    refine ⟨(l.equivalence g).property, ?_⟩
    apply (clearWaistChord_iff_lift_component _ _ p.property.2.1 _ _).mpr
    change (l.equivalence g : PSL2) • x ∈ waistLiftSide p
    rw [CoherentLift.lift_action, ← hSide]
    have hg' : (fun z : ℍ => (g : SL(2, ℝ)) • z) '' cutComponent Δ F x = cutComponent Δ F x := hg
    rw [← hg']
    exact mem_image_of_mem _ (mem_cutComponent Δ F x hX)
  have haK : a₀ ∈ K.val.group := hGK (hStab d hdStab)
  let lK := CoherentLift.restrictLift l K.val.group hK
  have hKΔ : lK.group ≤ Δ := CoherentLift.restrictLift_group_le l K.val.group hK
  have hGSL : pieceGroup Δ F x ≤ lK.group := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨⟨l.equivalence g, hGK (hStab g hg)⟩, ?_⟩
    change ((l.equivalence.symm (l.equivalence g) : Δ) : SL(2, ℝ)) = g
    simp only [MulEquiv.symm_apply_apply]
  have hKAxis :
      (⋃ e : lK.group, (fun z : ℍ => (e : SL(2, ℝ)) • z) '' axisLift Δ c b) =
        translatedAxis K a₀ := by
    rw [← hAxis]
    ext z
    simp only [translatedAxis, mem_iUnion, mem_image]
    constructor
    · rintro ⟨g, w, hw, he⟩
      exact ⟨lK.equivalence g, w, hw, (CoherentLift.lift_action (Deck K) lK g w).trans he⟩
    · rintro ⟨g, w, hw, he⟩
      let e := lK.equivalence.symm g
      have hg : (g : PSL2) • w = (e : SL(2, ℝ)) • w := by
        simpa only [e, MulEquiv.apply_symm_apply] using CoherentLift.lift_action (Deck K) lK e w
      exact ⟨e, w, hw, hg.symm.trans he⟩
  have hC := separating_cut_lift_eq_in_subgroup Δ c hs x y hXS hyC hSepC b hB lK.group hKΔ hGSL
  rw [hKAxis, hSide] at hC
  have hxK : x ∉ translatedAxis K a₀ := by
    intro hxCut
    have hh : x ∈ connectedComponentIn (translatedAxis K a₀)ᶜ x :=
      hC ▸ (mem_connectedComponentIn p.property.2.2 : x ∈ waistLiftSide p)
    exact (connectedComponentIn_subset _ _ hh) hxCut
  let q : WaistSideRoot := ⟨((K, a₀), x), haK, hAx, hxK⟩
  have hComp : waistLiftSide p = waistLiftSide q := hC
  have hGroup := waistSideGroup_eq_of_lift_eq p q hK hGK rfl hComp
  have hp₀ : IsPrimitiveIn Γ.val.group a₀ := by
    apply (CoherentLift.primitiveIn_iff (Deck Γ) l d).mpr
    refine ⟨?_, ?_⟩
    · intro h
      have hne := hAx
      have heA : a₀ = 1 := congrArg Subtype.val (show l.equivalence d = 1 by rw [h, map_one])
      rw [heA] at hne
      obtain ⟨g, hg, L, hL, hgL⟩ := hne
      have hh := hg.injective (show g 0 = g (0 + L) by simpa only [one_smul] using hgL 0)
      linarith only [hh, hL]
    · intro z m hm hePow
      apply u.primitive (deckEquiv Δ (b⁻¹ * z * b)) m hm
      rw [← map_pow, hDeck]
      congr 1
      have hh := map_pow (MulAut.conj b⁻¹) z m
      change b⁻¹ * z ^ m * (b⁻¹)⁻¹ = (b⁻¹ * z * (b⁻¹)⁻¹) ^ m at hh
      rw [inv_inv, hePow] at hh
      rw [← hh]
      dsimp only [d]
      group
  have hpK : IsPrimitiveIn K.val.group a₀ :=
    ⟨haK, hp₀.2.1, fun z hz m hm => hp₀.2.2 z (hK hz) m hm⟩
  have hOrigAxis : translatedAxis Γ a₀ = translatedAxis Γ a := by
    rw [native_translatedAxis_eq_preimage_SL Γ l a₀, native_translatedAxis_eq_preimage_SL Γ l a,
      hAxis, projection_axisLift, hTrace]
  have hsK : hasSimpleWaistTrace K a₀ := by
    have hInj : InjOn (projection Γ ∘ f) (Ico 0 u.period) := by
      intro r hr s hs' he
      obtain ⟨g, hg⟩ := (projection_eq_iff Γ (f r) (f s)).mp he
      change (g : PSL2) • f r = f s at hg
      let e := l.equivalence.symm g
      have hMove : (e : SL(2, ℝ)) • f r = f s := by
        rw [← CoherentLift.lift_action (Deck Γ) l e]
        simpa only [e, MulEquiv.apply_symm_apply] using hg
      have hSame := (slProjection_eq_iff Δ (f r) (f s)).mpr ⟨e, hMove⟩
      have hDrop (t : ℝ) : π (f t) = π (u.axis t) := slProjection_smul Δ b _
      change π (f r) = π (f s) at hSame
      rw [hDrop r, hDrop s] at hSame
      exact hs hr hs' hSame
    have hsA := (hasSimpleWaistTrace_iff_proj_injective Γ a₀ hp₀.1 f hf u.period u.period_pos ht).mpr hInj
    exact fun g hg hInt => hsA g (hK hg) hInt
  have hLen₀ : pslWaistLength a₀ = pslWaistLength a :=
    (pslWaistLength_eq_period a₀ f hf u.period u.period_pos ht).trans hLen
  refine ⟨q, rfl, rfl, hp₀, hpK, hsK, hLen₀, hOrigAxis, ?_, hComp.symm, hGroup.symm, ?_, ?_⟩
  · rw [hAxis, ← hSide]
    exact hB
  · intro t
    change closure (waistLiftSide q) \ {z | groupDeepCusp (waistSideGroup q) z t} =
      closure (waistLiftSide p) \ {z | groupDeepCusp (waistSideGroup p) z t}
    rw [← hComp, ← hGroup]
  · change cuspConjugate Γ a a₀
    have hD : a₀ = (l.equivalence b : PSL2) * (l.equivalence v : PSL2) * (l.equivalence b : PSL2)⁻¹ := by
      simp only [a₀, d, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    change cuspConjugate Γ a (l.equivalence v : PSL2) at hClass
    obtain ⟨g, hg, he | he⟩ := hClass
    · refine ⟨(l.equivalence b : PSL2) * g, Γ.val.group.mul_mem (l.equivalence b).property hg,
        Or.inl ?_⟩
      rw [hD, he]
      group
    · refine ⟨(l.equivalence b : PSL2) * g, Γ.val.group.mul_mem (l.equivalence b).property hg,
        Or.inr ?_⟩
      rw [hD, he]
      group

/-- Forgetting the particular class name keeps the entire reconstructed
cap and all its standard cusp truncations. -/
theorem native_separating_waist_reconstructed_in_subgroup
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (y : SLOrbit l.group) (hy : y ∉ slProjection l.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y)
    (K : SurfaceGroup) (hK : K.val.group ≤ p.val.1.1.val.group)
    (hGK : (waistSideGroup p).val.group ≤ K.val.group) :
    ∃ q : WaistSideRoot, q.val.1.1 = K ∧ q.val.2 = p.val.2 ∧
      IsPrimitiveIn p.val.1.1.val.group q.val.1.2 ∧ IsPrimitiveIn K.val.group q.val.1.2 ∧
      hasSimpleWaistTrace K q.val.1.2 ∧ pslWaistLength q.val.1.2 = pslWaistLength p.val.1.2 ∧
      translatedAxis p.val.1.1 q.val.1.2 = translatedAxis p.val.1.1 p.val.1.2 ∧
      axisSet q.val.1.2 ⊆ frontier (closure (waistLiftSide p)) ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      ∀ t : ℝ, waistRetainedLift q t = waistRetainedLift p t := by
  obtain ⟨q, hq, hRoot, hp₀, hpK, hsK, hLen, hAxis, hAttach, hComp, hGroup, hRet, _⟩ :=
    native_separating_waist_reconstructed_in_subgroup_with_class p l hp hSimple y hy hSep K hK hGK
  exact ⟨q, hq, hRoot, hp₀, hpK, hsK, hLen, hAxis, hAttach, hComp, hGroup, hRet⟩

/-- The exact W.1 subgroup of the primitive measured-ball window recovers
the original attached waist, its length, the full closed cap and all
standard truncations, using only the original retained diameter. -/
theorem native_separating_waist_reconstructed_in_primitive_ball
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (y : SLOrbit l.group) (hy : y ∉ slProjection l.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y)
    (r : ℝ≥0) (hfin : (primitiveWindow p.val.1.1.val.group (4 * (r : ℝ) + 1)).Finite)
    (t D ε : ℝ) (ht : 0 ≤ t) (hD : 0 ≤ D) (hε : 0 < ε) (hRoot : ¬waistSideDeepCusp p t)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D)
    (hBudget : 2 * (dist UpperHalfPlane.I p.val.2 + (D + ε)) ≤ 4 * (r : ℝ)) :
    let K := generatedSurface (primitiveGoodConfiguration p.val.1.1 (4 * (r : ℝ) + 1) hfin)
    ∃ q : WaistSideRoot, q.val.1.1 = K ∧ q.val.2 = p.val.2 ∧
      IsPrimitiveIn p.val.1.1.val.group q.val.1.2 ∧ IsPrimitiveIn K.val.group q.val.1.2 ∧
      hasSimpleWaistTrace K q.val.1.2 ∧ pslWaistLength q.val.1.2 = pslWaistLength p.val.1.2 ∧
      translatedAxis p.val.1.1 q.val.1.2 = translatedAxis p.val.1.1 p.val.1.2 ∧
      axisSet q.val.1.2 ⊆ frontier (closure (waistLiftSide p)) ∧
      waistLiftSide q = waistLiftSide p ∧ waistSideGroup q = waistSideGroup p ∧
      ∀ s : ℝ, waistRetainedLift q s = waistRetainedLift p s :=
  native_separating_waist_reconstructed_in_subgroup p l hp hSimple y hy hSep _
    (generated_primitive_le p.val.1.1 _ hfin)
    (waistSideGroup_le_primitiveBallGroup p l r hfin hSimple t D ε ht hD hε hRoot hDist hBudget)

/-- The separation condition rules out extra identifications on the
actual boundary of the cap. The statement uses the same native group
and side stabilizer as the screened-ball reconstruction. -/
theorem native_separating_waist_closed_projection_fiber
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (y : SLOrbit l.group) (hy : y ∉ slProjection l.group '' axisSet p.val.1.2)
    (hSep : connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ
        (slProjection l.group p.val.2) ≠
      connectedComponentIn (slProjection l.group '' axisSet p.val.1.2)ᶜ y)
    (v w : ℍ) (hv : v ∈ closure (waistLiftSide p)) (hw : w ∈ closure (waistLiftSide p))
    (he : projection p.val.1.1 v = projection p.val.1.1 w) :
    ∃ g : Deck (waistSideGroup p), (g : PSL2) • v = w := by
  classical
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let Δ := l.group
  let : DiscreteTopology Δ := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul Δ ℍ := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨c, hTrace, hSimp, _, _⟩ :=
    exists_SL_class_of_native_simple_waist Γ l a hp p.property.2.1 hSimple
  have hCut : cutTrace Δ {c} = Classes.trace Δ c := by ext z; simp [cutTrace]
  have hUp : upstairsCut Δ {c} = translatedAxis Γ a := by
    rw [upstairsCut, hCut, hTrace, ← native_translatedAxis_eq_preimage_SL Γ l a]
  have hSide : cutComponent Δ {c} x = waistLiftSide p := by
    change connectedComponentIn (upstairsCut Δ {c})ᶜ x = connectedComponentIn (translatedAxis Γ a)ᶜ x
    rw [hUp]
  have hx : slProjection Δ x ∉ Classes.trace Δ c := by
    rw [hTrace]
    intro hx
    exact p.property.2.2 ((native_translatedAxis_eq_preimage_SL Γ l a).symm ▸ hx)
  have hy' : y ∉ Classes.trace Δ c := by rw [hTrace]; exact hy
  have hSep' : connectedComponentIn (Classes.trace Δ c)ᶜ (slProjection Δ x) ≠
      connectedComponentIn (Classes.trace Δ c)ᶜ y := by rw [hTrace]; exact hSep
  have hSL : slProjection Δ v = slProjection Δ w := by
    obtain ⟨b, hb⟩ := (projection_eq_iff Γ v w).mp he
    change (b : PSL2) • v = w at hb
    let d := l.equivalence.symm b
    apply (slProjection_eq_iff _ _ _).mpr
    refine ⟨d, ?_⟩
    change (d : SL(2, ℝ)) • v = w
    rw [← CoherentLift.lift_action (Deck Γ) l]
    simpa only [d, MulEquiv.apply_symm_apply] using hb
  have hvC : v ∈ pieceDomain Δ {c} x := by change v ∈ closure (cutComponent Δ {c} x); rwa [hSide]
  have hwC : w ∈ pieceDomain Δ {c} x := by change w ∈ closure (cutComponent Δ {c} x); rwa [hSide]
  obtain ⟨d, hD, hd⟩ := (separate_waist_closed_lift_projection_fiber Δ c hSimp x y hx hy'
    hSep' v w hvC hwC).mp hSL
  have hxD : d • x ∈ cutComponent Δ {c} x := by
    have hInv : (fun z : ℍ => d • z) '' cutComponent Δ {c} x = cutComponent Δ {c} x := hD
    have hMem : x ∈ cutComponent Δ {c} x := hSide.symm ▸ mem_connectedComponentIn p.property.2.2
    rw [← hInv]
    exact mem_image_of_mem _ hMem
  have hdG : (l.equivalence d : PSL2) ∈ (waistSideGroup p).val.group := by
    apply (mem_waistSideStabilizer_iff p _).mpr
    refine ⟨(l.equivalence d).property, ?_⟩
    apply (clearWaistChord_iff_lift_component _ _ p.property.2.1 _ _).mpr
    change (l.equivalence d : PSL2) • x ∈ waistLiftSide p
    rw [CoherentLift.lift_action, ← hSide]
    exact hxD
  exact ⟨⟨l.equivalence d, hdG⟩, (CoherentLift.lift_action (Deck Γ) l d v).trans hd⟩

/-- The original full lifted simple waist has zero physical Poincare area. -/
theorem native_simple_waist_lifts_volume_zero
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (a : PSL2)
    (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a) (hs : hasSimpleWaistTrace Γ a) :
    volume (translatedAxis Γ a) = 0 := by
  classical
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨c, hTrace, _, _, _⟩ := exists_SL_class_of_native_simple_waist Γ l a hp ha hs
  have hCut : cutTrace l.group {c} = Classes.trace l.group c := by ext z; simp [cutTrace]
  have hUp : upstairsCut l.group {c} = translatedAxis Γ a := by
    rw [upstairsCut, hCut, hTrace, ← native_translatedAxis_eq_preimage_SL Γ l a]
  rw [← hUp]
  exact upstairsCut_volume_zero l.group {c}

/-- The actual closed native waist lift is convex and its entire frontier
consists of true translated waist lifts. -/
theorem native_waistLift_closed_geometry
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) :
    WP.Geometry.HyperbolicModel.ConvexDomain.GeodesicallyConvex (closure (waistLiftSide p)) ∧
      frontier (closure (waistLiftSide p)) ⊆ translatedAxis p.val.1.1 p.val.1.2 := by
  classical
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let Δ := l.group
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨c, hTrace, _, _, _⟩ := exists_SL_class_of_native_simple_waist Γ l a hp p.property.2.1 hs
  have hCut : cutTrace Δ {c} = Classes.trace Δ c := by ext z; simp [cutTrace]
  have hUp : upstairsCut Δ {c} = translatedAxis Γ a := by
    rw [upstairsCut, hCut, hTrace, ← native_translatedAxis_eq_preimage_SL Γ l a]
  have hSide : cutComponent Δ {c} x = waistLiftSide p := by
    change connectedComponentIn (upstairsCut Δ {c})ᶜ x = connectedComponentIn (translatedAxis Γ a)ᶜ x
    rw [hUp]
  have hx : x ∈ cutOpen Δ {c} := by
    change x ∉ upstairsCut Δ {c}
    rw [hUp]
    exact p.property.2.2
  rw [← hSide]
  refine ⟨pieceDomain_geodesicallyConvex Δ {c} x, ?_⟩
  change frontier (pieceDomain Δ {c} x) ⊆ translatedAxis Γ a
  rw [← hUp]
  exact pieceDomain_frontier_subset_cut Δ {c} x hx

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
