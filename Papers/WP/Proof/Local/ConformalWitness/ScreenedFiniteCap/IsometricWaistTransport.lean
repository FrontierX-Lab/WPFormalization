import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SeparationBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspDepth
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.Joint.CanonicalDeck

/-! The geometric waist and cusp data are unchanged by full conjugacy of
the actual deck actions, whether or not the conjugating isometry reverses
orientation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WordGraphBorel WP.V5.Local.AxisIntersection
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- Equality of full deck actions in the actual isometry group. -/
abbrev IsometricDeckConjugacy (Γ Δ : SurfaceGroup) (E : DeckIsometry) : Prop :=
  (Γ.val.group.map pslToIsometryHom).map (MulAut.conj E).toMonoidHom =
    Δ.val.group.map pslToIsometryHom

private def actionImageEquiv (Γ : SurfaceGroup) :
    Deck Γ ≃* Γ.val.group.map pslToIsometryHom :=
  Γ.val.group.equivMapOfInjective pslToIsometryHom pslToIsometryHom_injective

/-- The isomorphism acts on the original deck groups, retaining each
specific based representative. -/
def isometricDeckEquiv (Γ Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy Γ Δ E) : Deck Γ ≃* Deck Δ :=
  (actionImageEquiv Γ).trans
    (((Γ.val.group.map pslToIsometryHom).equivMapOfInjective
        (MulAut.conj E).toMonoidHom (MulAut.conj E).injective).trans
      ((MulEquiv.subgroupCongr h).trans (actionImageEquiv Δ).symm))

theorem isometricDeckEquiv_hom (Γ Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy Γ Δ E) (a : Deck Γ) :
    pslToIsometryHom (isometricDeckEquiv Γ Δ E h a : PSL2) =
      (MulAut.conj E) (pslToIsometryHom a) := by
  let A := actionImageEquiv Δ
  let B := (Γ.val.group.map pslToIsometryHom).equivMapOfInjective
      (MulAut.conj E).toMonoidHom (MulAut.conj E).injective
  let c := MulEquiv.subgroupCongr h (B (actionImageEquiv Γ a))
  exact congrArg Subtype.val (A.apply_symm_apply c)

theorem isometricDeckEquiv_action (Γ Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy Γ Δ E) (a : Deck Γ) (z : ℍ) :
    E ((a : PSL2) • z) = ((isometricDeckEquiv Γ Δ E h a : Deck Δ) : PSL2) • E z := by
  have he := isometricDeckEquiv_hom Γ Δ E h a
  have hAct := congrArg (fun F : DeckIsometry => F (E z)) he
  change (_ : PSL2) • E z = (E * pslToIsometryHom a * E⁻¹) (E z) at hAct
  simp only [IsometryEquiv.mul_apply, pslToIsometryHom_apply] at hAct
  change _ = E ((a : PSL2) • E.symm (E z)) at hAct
  rw [E.symm_apply_apply] at hAct
  exact hAct.symm

variable {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)

private theorem isometricDeckEquiv_action_symm (b : Deck Δ) (z : ℍ) :
    E.symm ((b : PSL2) • z) = (((isometricDeckEquiv Γ Δ E h).symm b : Deck Γ) : PSL2) • E.symm z := by
  have he := isometricDeckEquiv_action Γ Δ E h ((isometricDeckEquiv Γ Δ E h).symm b) (E.symm z)
  rw [MulEquiv.apply_symm_apply, E.apply_symm_apply] at he
  apply E.injective
  rw [E.apply_symm_apply, he]

theorem axial_isometricDeckEquiv_iff (a : Deck Γ) :
    IsAxial (isometricDeckEquiv Γ Δ E h a : PSL2) ↔ IsAxial (a : PSL2) := by
  constructor
  · rintro ⟨f, hf, P, hP, hF⟩
    refine ⟨E.symm ∘ f, E.symm.isometry.comp hf, P, hP, fun s => ?_⟩
    have he := isometricDeckEquiv_action_symm h (isometricDeckEquiv Γ Δ E h a) (f s)
    rw [MulEquiv.symm_apply_apply, hF] at he
    exact he.symm
  · rintro ⟨f, hf, P, hP, hF⟩
    refine ⟨E ∘ f, E.isometry.comp hf, P, hP, fun s => ?_⟩
    have he := isometricDeckEquiv_action Γ Δ E h a (f s)
    rw [hF] at he
    exact he.symm

theorem primitive_isometricDeckEquiv_iff (a : Deck Γ) :
    IsPrimitiveIn Δ.val.group (isometricDeckEquiv Γ Δ E h a : PSL2) ↔
      IsPrimitiveIn Γ.val.group (a : PSL2) := by
  let e := isometricDeckEquiv Γ Δ E h
  constructor
  · intro ha
    refine ⟨a.property, fun he => ha.2.1 ?_, ?_⟩
    · have hOne : a = 1 := Subtype.ext he
      change ((e a : Deck Δ) : PSL2) = 1
      rw [hOne, map_one]
      rfl
    · intro b hb m hm he
      let c : Deck Γ := ⟨b, hb⟩
      have hc : c ^ m = a := Subtype.ext he
      apply ha.2.2 (e c : PSL2) (e c).property m hm
      exact congrArg Subtype.val ((map_pow e c m).symm.trans (congrArg e hc))
  · intro ha
    refine ⟨(e a).property, fun he => ha.2.1 ?_, ?_⟩
    · have hOne : e a = 1 := Subtype.ext he
      exact congrArg Subtype.val (e.injective (hOne.trans (map_one e).symm))
    · intro b hb m hm he
      let c : Deck Δ := ⟨b, hb⟩
      have hc : c ^ m = e a := Subtype.ext he
      apply ha.2.2 (e.symm c : PSL2) (e.symm c).property m hm
      exact congrArg Subtype.val ((map_pow e.symm c m).symm.trans
        ((congrArg e.symm hc).trans (e.symm_apply_apply a)))

theorem axisSet_isometricDeckEquiv (a : Deck Γ) (ha : IsAxial (a : PSL2)) :
    axisSet (isometricDeckEquiv Γ Δ E h a : PSL2) = E '' axisSet (a : PSL2) := by
  obtain ⟨f, hf, P, hP, hF⟩ := ha
  have hTrans (s : ℝ) : (isometricDeckEquiv Γ Δ E h a : PSL2) • (E ∘ f) s =
      (E ∘ f) (s + P) := by
    have he := isometricDeckEquiv_action Γ Δ E h a (f s)
    rw [hF] at he
    exact he.symm
  rw [axisSet_eq_range _ _ (E.isometry.comp hf) _ hP hTrans, axisSet_eq_range _ _ hf _ hP hF,
    Set.range_comp]

theorem translatedAxis_isometricDeckEquiv (a : Deck Γ) (ha : IsAxial (a : PSL2)) :
    translatedAxis Δ (isometricDeckEquiv Γ Δ E h a : PSL2) = E '' translatedAxis Γ (a : PSL2) := by
  let e := isometricDeckEquiv Γ Δ E h
  ext z
  constructor
  · intro hz
    obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.mp hz
    -- Use the actual inverse deck at the same source sheet.
    obtain ⟨v, hv, rfl⟩ : w ∈ E '' axisSet (a : PSL2) := axisSet_isometricDeckEquiv h a ha ▸ hw
    have he := isometricDeckEquiv_action Γ Δ E h (e.symm b) v
    change E (((e.symm b : Deck Γ) : PSL2) • v) = ((e (e.symm b) : Deck Δ) : PSL2) • E v at he
    rw [e.apply_symm_apply] at he
    exact ⟨(e.symm b : PSL2) • v, mem_iUnion.mpr ⟨e.symm b, v, hv, rfl⟩, he⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨b, w, hw, rfl⟩ := mem_iUnion.mp hu
    have hwE : E w ∈ axisSet (e a : PSL2) := axisSet_isometricDeckEquiv h a ha ▸
      mem_image_of_mem E hw
    exact mem_iUnion.mpr ⟨e b, E w, hwE, (isometricDeckEquiv_action Γ Δ E h b w).symm⟩

/-- Exact isometric transport of the actual rooted lifted side. -/
def isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E) : WaistSideRoot := by
  let a : Deck p.val.1.1 := ⟨p.val.1.2, p.property.1⟩
  let b := isometricDeckEquiv p.val.1.1 Δ E h a
  refine ⟨((Δ, b.val), E p.val.2), b.property, (axial_isometricDeckEquiv_iff h a).mpr p.property.2.1, ?_⟩
  rw [translatedAxis_isometricDeckEquiv h a p.property.2.1]
  rintro ⟨z, hz, hzE⟩
  exact p.property.2.2 (E.injective hzE ▸ hz)

theorem waistLiftSide_isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E) :
    waistLiftSide (isometricWaistSideRoot p Δ E h) = E '' waistLiftSide p := by
  let a : Deck p.val.1.1 := ⟨p.val.1.2, p.property.1⟩
  let e := E.toHomeomorph
  change connectedComponentIn (translatedAxis Δ (isometricDeckEquiv p.val.1.1 Δ E h a : PSL2))ᶜ
    (E p.val.2) = e '' connectedComponentIn (translatedAxis p.val.1.1 p.val.1.2)ᶜ p.val.2
  rw [e.image_connectedComponentIn p.property.2.2, e.image_compl,
    translatedAxis_isometricDeckEquiv h a p.property.2.1]
  rfl

/-- Every original base point and every corresponding deck translate
have exactly the same displacement. -/
theorem dist_isometricDeckEquiv (a : Deck Γ) (x : ℍ) :
    dist (E x) ((isometricDeckEquiv Γ Δ E h a : PSL2) • E x) = dist x ((a : PSL2) • x) := by
  rw [← isometricDeckEquiv_action Γ Δ E h a x, E.dist_eq]

private theorem sameWaistSide_isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup)
    (E : DeckIsometry) (h : IsometricDeckConjugacy p.val.1.1 Δ E) (y : ℍ) :
    let q := isometricWaistSideRoot p Δ E h
    sameWaistSide q.val.1.1 q.val.1.2 q.val.2 (E y) ↔
      sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y := by
  let Γ := p.val.1.1
  let q := isometricWaistSideRoot p Δ E h
  let e := isometricDeckEquiv Γ Δ E h
  let a : Deck Γ := ⟨p.val.1.2, p.property.1⟩
  have hP (z : ℍ) : clearWaistChord Γ a p.val.2 z ↔ z ∈ waistLiftSide p :=
    clearWaistChord_iff_lift_component Γ a p.property.2.1 p.val.2 z
  have hQ (z : ℍ) : clearWaistChord Δ (e a : PSL2) (E p.val.2) z ↔ z ∈ waistLiftSide q :=
    clearWaistChord_iff_lift_component Δ (e a : PSL2) q.property.2.1 (E p.val.2) z
  have hSide := waistLiftSide_isometricWaistSideRoot p Δ E h
  change (∃ b ∈ Δ.val.group, clearWaistChord Δ (e a : PSL2) (E p.val.2) (b • E y)) ↔
    (∃ b ∈ Γ.val.group, clearWaistChord Γ a p.val.2 (b • y))
  constructor
  · rintro ⟨b, hb, hbQ⟩
    let B : Deck Δ := ⟨b, hb⟩
    let g := e.symm B
    have he := isometricDeckEquiv_action Γ Δ E h g y
    change E ((g : PSL2) • y) = ((e g : Deck Δ) : PSL2) • E y at he
    rw [show e g = B from e.apply_symm_apply B] at he
    have hM := (hQ _).mp hbQ
    rw [hSide, ← he] at hM
    obtain ⟨z, hz, hzB⟩ := hM
    refine ⟨g.val, g.property, (hP _).mpr ?_⟩
    exact E.injective hzB ▸ hz
  · rintro ⟨b, hb, hbP⟩
    let g : Deck Γ := ⟨b, hb⟩
    refine ⟨(e g : PSL2), (e g).property, (hQ _).mpr ?_⟩
    rw [hSide, ← isometricDeckEquiv_action Γ Δ E h g y]
    exact ⟨b • y, (hP _).mp hbP, rfl⟩

/-- An actual second complementary side is preserved by the same
isometry as the waist and the chosen open side. -/
theorem waistSeparates_isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup)
    (E : DeckIsometry) (h : IsometricDeckConjugacy p.val.1.1 Δ E) :
    waistSeparates (isometricWaistSideRoot p Δ E h) ↔ waistSeparates p := by
  let a : Deck p.val.1.1 := ⟨p.val.1.2, p.property.1⟩
  have hA := translatedAxis_isometricDeckEquiv h a p.property.2.1
  have hMem (y : ℍ) : E y ∈ translatedAxis Δ
      (isometricDeckEquiv p.val.1.1 Δ E h a : PSL2) ↔
      y ∈ translatedAxis p.val.1.1 p.val.1.2 := by
    rw [hA, E.injective.mem_set_image]
  constructor
  · rintro ⟨y, hy, hN⟩
    obtain ⟨z, rfl⟩ := E.surjective y
    exact ⟨z, fun hz => hy ((hMem z).mpr hz), fun hz =>
      hN ((sameWaistSide_isometricWaistSideRoot p Δ E h z).mpr hz)⟩
  · rintro ⟨y, hy, hN⟩
    exact ⟨E y, fun hy' => hy ((hMem y).mp hy'), fun hy' =>
      hN ((sameWaistSide_isometricWaistSideRoot p Δ E h y).mp hy')⟩

/-- The original deck stabilizers of the same geometric side are conjugate
by the full isometry used to read the upstairs components. -/
theorem waistSideGroup_isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup)
    (E : DeckIsometry) (h : IsometricDeckConjugacy p.val.1.1 Δ E) :
    IsometricDeckConjugacy (waistSideGroup p) (waistSideGroup (isometricWaistSideRoot p Δ E h)) E := by
  let Γ := p.val.1.1
  let q := isometricWaistSideRoot p Δ E h
  let e := isometricDeckEquiv Γ Δ E h
  let a : Deck Γ := ⟨p.val.1.2, p.property.1⟩
  have hSide := waistLiftSide_isometricWaistSideRoot p Δ E h
  have hMem (b : Deck Γ) : (e b : PSL2) ∈ (waistSideGroup q).val.group ↔
      (b : PSL2) ∈ (waistSideGroup p).val.group := by
    change (e b : PSL2) ∈ waistSideStabilizer q ↔ (b : PSL2) ∈ waistSideStabilizer p
    rw [mem_waistSideStabilizer_iff, mem_waistSideStabilizer_iff,
      clearWaistChord_iff_lift_component _ _ q.property.2.1,
      clearWaistChord_iff_lift_component _ _ p.property.2.1]
    change ((e b : PSL2) ∈ Δ.val.group ∧ (e b : PSL2) • E p.val.2 ∈ waistLiftSide q) ↔
      ((b : PSL2) ∈ Γ.val.group ∧ (b : PSL2) • p.val.2 ∈ waistLiftSide p)
    rw [hSide, ← isometricDeckEquiv_action Γ Δ E h b p.val.2, E.injective.mem_set_image]
    simp only [(e b).property, b.property, true_and]
  ext g
  rw [Subgroup.mem_map, Subgroup.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hf
    let B : Deck Γ := ⟨b, waistSideStabilizer_le p hb⟩
    exact ⟨(e B : PSL2), (hMem B).mpr hb, isometricDeckEquiv_hom Γ Δ E h B⟩
  · rintro ⟨b, hb, rfl⟩
    let B : Deck Δ := ⟨b, waistSideStabilizer_le q hb⟩
    let G := e.symm B
    have hGB : e G = B := e.apply_symm_apply B
    have hG : (G : PSL2) ∈ (waistSideGroup p).val.group := (hMem G).mp (by rwa [hGB])
    refine ⟨pslToIsometryHom (G : PSL2), Subgroup.mem_map.mpr ⟨(G : PSL2), hG, rfl⟩, ?_⟩
    have hg := isometricDeckEquiv_hom Γ Δ E h G
    change pslToIsometryHom (e G : PSL2) = _ at hg
    rw [hGB] at hg
    exact hg.symm

include h in
/-- The actual normalized cusp depth test is preserved under full deck
conjugacy, with the original signed strict displacement threshold. -/
theorem groupDeepCusp_isometricDeckConjugacy_iff (x : ℍ) (t : ℝ) :
    groupDeepCusp Δ (E x) t ↔ groupDeepCusp Γ x t := by
  let e := isometricDeckEquiv Γ Δ E h
  constructor
  · rintro ⟨a, ha, hOne, hAx, hDist⟩
    let A : Deck Δ := ⟨a, ha⟩
    let B := e.symm A
    have hAB : e B = A := e.apply_symm_apply A
    have hAx' : ¬IsAxial (B : PSL2) := by
      apply (not_congr (axial_isometricDeckEquiv_iff h B)).mp
      change ¬IsAxial (e B : PSL2)
      rwa [hAB]
    refine ⟨(B : PSL2), B.property, ?_, hAx', ?_⟩
    · intro he
      have he' : B = 1 := Subtype.ext he
      have hOne' : A = 1 := hAB ▸ ((congrArg e he').trans (map_one e))
      exact hOne (congrArg Subtype.val hOne')
    · have he := dist_isometricDeckEquiv h B x
      change dist (E x) ((e B : PSL2) • E x) = _ at he
      rw [hAB] at he
      exact he ▸ hDist
  · rintro ⟨a, ha, hOne, hAx, hDist⟩
    let A : Deck Γ := ⟨a, ha⟩
    refine ⟨(e A : PSL2), (e A).property, ?_,
      (not_congr (axial_isometricDeckEquiv_iff h A)).mpr hAx, ?_⟩
    · intro he
      have he' : e A = 1 := Subtype.ext he
      exact hOne (congrArg Subtype.val (e.injective (he'.trans (map_one e).symm)))
    · rw [dist_isometricDeckEquiv h A x]
      exact hDist

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
