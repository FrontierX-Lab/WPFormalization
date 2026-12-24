import Papers.WP.Proof.Topology.RationalMayerVietorisCoverNaturality

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set unitInterval _root_.Topology

namespace WP.Topology.RationalNativeGraph

/-- The parameter reversal retains the two endpoint labels even for a loop. -/
def turn (r : Bool) : I → I := if r then unitInterval.symm else id

lemma continuous_turn (r : Bool) : Continuous (turn r) := by
  cases r
  · exact continuous_id
  · exact continuous_symm

lemma turn_injective (r : Bool) : Function.Injective (turn r) := by
  cases r
  · exact Function.injective_id
  · exact symmHomeomorph.injective

lemma turn_mem_open (r : Bool) (t : I) :
    (0 < (turn r t : ℝ) ∧ (turn r t : ℝ) < 1) ↔
      0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  cases r
  · rfl
  · change (0 < 1 - (t : ℝ) ∧ 1 - (t : ℝ) < 1) ↔ _
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

lemma turn_ne_half (r : Bool) (t : I) :
    (turn r t : ℝ) ≠ 1 / 2 ↔ (t : ℝ) ≠ 1 / 2 := by
  cases r
  · rfl
  · change 1 - (t : ℝ) ≠ 1 / 2 ↔ _
    constructor <;> intro h he <;> apply h <;> linarith

variable {X Y V J V' J' : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (d : Data X V J) (d' : Data Y V' J')
variable (ν : V → V') (edgeMap : J → J') (r : J → Bool)
variable (h₀ : ∀ j, vertex d' (ν (start d j)) = arc d' (edgeMap j) (turn (r j) 0))
variable (h₁ : ∀ j, vertex d' (ν (finish d j)) = arc d' (edgeMap j) (turn (r j) 1))

def normalizedLift : Parameters (V := V) (J := J) → Space d' :=
  Sum.elim (fun v => vertex d' (ν v)) (fun p => arc d' (edgeMap p.1) (turn (r p.1) p.2))

include h₀ h₁ in
lemma normalizedLift_arc_vertex (j : J) (t : I) (v : V)
    (h : arc d j t = vertex d v) :
    normalizedLift d' ν edgeMap r (.inr (j, t)) = normalizedLift d' ν edgeMap r (.inl v) := by
  have ht := (arc_mem_vertexSet_iff d j t).mp ⟨v, h.symm⟩
  rcases ht with rfl | rfl
  · have hv : start d j = v := space_vertex_injective d ((start_value d j).trans h)
    exact (h₀ j).symm.trans (congrArg (fun k => vertex d' (ν k)) hv)
  · have hv : finish d j = v := space_vertex_injective d ((finish_value d j).trans h)
    exact (h₁ j).symm.trans (congrArg (fun k => vertex d' (ν k)) hv)

include h₀ h₁ in
lemma normalizedLift_fibers (p q : Parameters (V := V) (J := J))
    (h : parameterMap d p = parameterMap d q) :
    normalizedLift d' ν edgeMap r p = normalizedLift d' ν edgeMap r q := by
  rcases p with v | ⟨i, s⟩ <;> rcases q with w | ⟨j, t⟩
  · exact congrArg (fun k => vertex d' (ν k)) (space_vertex_injective d h)
  · exact (normalizedLift_arc_vertex d d' ν edgeMap r h₀ h₁ j t v h.symm).symm
  · exact normalizedLift_arc_vertex d d' ν edgeMap r h₀ h₁ i s w h
  · by_cases ht₀ : t = 0
    · subst t
      exact (normalizedLift_arc_vertex d d' ν edgeMap r h₀ h₁ i s (start d j)
        (h.trans (start_value d j).symm)).trans (h₀ j)
    · by_cases ht₁ : t = 1
      · subst t
        exact (normalizedLift_arc_vertex d d' ν edgeMap r h₀ h₁ i s (finish d j)
          (h.trans (finish_value d j).symm)).trans (h₁ j)
      · have h₀t : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
          (fun e => ht₀ (Subtype.ext e.symm))
        have h₁t : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
          (fun e => ht₁ (Subtype.ext e))
        obtain ⟨hij, hst⟩ := d.fibers i j s t h₀t h₁t (congrArg Subtype.val h)
        subst j
        subst t
        rfl

variable [TopologicalSpace V] [DiscreteTopology V]
variable [TopologicalSpace J] [DiscreteTopology J]
lemma continuous_normalizedLift : Continuous (normalizedLift d' ν edgeMap r) := by
  apply continuous_sumElim.mpr
  refine ⟨continuous_of_discreteTopology, ?_⟩
  apply continuous_prod_of_discrete_left.mpr
  intro j
  exact (continuous_arc d' (edgeMap j)).comp (continuous_turn (r j))

variable [Finite V] [Finite J] [T2Space X]

/-- This map is constructed on the actual native graph, using its quotient topology. -/
def normalizedMap : C(Space d, Space d') :=
  ⟨descend (parameterMap d) (parameterMap_surjective d) (normalizedLift d' ν edgeMap r)
    (normalizedLift_fibers d d' ν edgeMap r h₀ h₁),
    continuous_descend (parameterMap d) (parameterMap_quotient d) _ _
      (continuous_normalizedLift d' ν edgeMap r)⟩

@[simp] lemma normalizedMap_vertex (v : V) :
    normalizedMap d d' ν edgeMap r h₀ h₁ (vertex d v) = vertex d' (ν v) :=
  descend_comp (parameterMap d) (parameterMap_surjective d) (normalizedLift d' ν edgeMap r)
    (normalizedLift_fibers d d' ν edgeMap r h₀ h₁) (.inl v)

@[simp] lemma normalizedMap_arc (j : J) (t : I) :
    normalizedMap d d' ν edgeMap r h₀ h₁ (arc d j t) = arc d' (edgeMap j) (turn (r j) t) :=
  descend_comp (parameterMap d) (parameterMap_surjective d) (normalizedLift d' ν edgeMap r)
    (normalizedLift_fibers d d' ν edgeMap r h₀ h₁) (.inr (j, t))

lemma normalizedMap_stars : MapsTo (normalizedMap d d' ν edgeMap r h₀ h₁) (stars d) (stars d') := by
  intro x hx
  obtain ⟨p, rfl⟩ := parameterMap_surjective d x
  rcases p with v | ⟨j, t⟩
  · rw [parameterMap_vertex, normalizedMap_vertex]
    exact vertex_not_midpoint d' (ν v)
  · rw [parameterMap_arc, normalizedMap_arc, arc_mem_stars_iff, turn_ne_half]
    exact (arc_mem_stars_iff d j t).mp hx

lemma normalizedMap_edges : MapsTo (normalizedMap d d' ν edgeMap r h₀ h₁) (edges d) (edges d') := by
  intro x hx
  obtain ⟨p, rfl⟩ := parameterMap_surjective d x
  rcases p with v | ⟨j, t⟩
  · exact (hx ⟨v, rfl⟩).elim
  · rw [parameterMap_arc, normalizedMap_arc, arc_mem_edges_iff, turn_mem_open]
    exact (arc_mem_edges_iff d j t).mp hx

variable [TopologicalSpace V'] [DiscreteTopology V']
variable [TopologicalSpace J'] [DiscreteTopology J']
variable [Finite V'] [Finite J'] [T2Space Y]

/-- The finite map acts on darts, not just on their possibly equal endpoint values. -/
def signedDartMap (p : J × Fin 2) : J' × Fin 2 :=
  (edgeMap p.1, if r p.1 then if p.2 = 0 then 1 else 0 else p.2)

omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
  [Finite V] [Finite J] [T2Space X] [TopologicalSpace V'] [DiscreteTopology V']
  [TopologicalSpace J'] [DiscreteTopology J'] [Finite V'] [Finite J'] [T2Space Y] in
lemma turn_side (j : J) (t : I) (ht : (t : ℝ) ≠ 1 / 2) :
    (if (turn (r j) t : ℝ) < 1 / 2 then (0 : Fin 2) else 1) =
      (signedDartMap edgeMap r (j, if (t : ℝ) < 1 / 2 then 0 else 1)).2 := by
  cases hr : r j
  · simp [turn, signedDartMap, hr]
  · by_cases hl : (t : ℝ) < 1 / 2
    · have hn : ¬ 1 - (t : ℝ) < 1 / 2 := by linarith
      simp only [turn, signedDartMap, hr, ↓reduceIte, coe_symm_eq,
        hl, hn]
    · have hh : 1 - (t : ℝ) < 1 / 2 := by
        have he : (t : ℝ) ≠ 1 / 2 := ht
        have hg : 1 / 2 < (t : ℝ) := lt_of_le_of_ne (le_of_not_gt hl) he.symm
        linarith
      simp only [turn, signedDartMap, hr, ↓reduceIte, coe_symm_eq,
        hl, hh]
      decide

omit [TopologicalSpace V'] [DiscreteTopology V'] [TopologicalSpace J']
  [DiscreteTopology J'] [Finite V'] [Finite J'] [T2Space Y] in
lemma overlap_code_arc (j : J) (t : I) (hopen : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (hhalf : (t : ℝ) ≠ 1 / 2) :
    overlapHomotopyEquiv d
      ⟨arc d j t, (arc_mem_stars_iff d j t).mpr hhalf,
        (arc_mem_edges_iff d j t).mpr hopen⟩ =
      (j, if (t : ℝ) < 1 / 2 then 0 else 1) := by
  let p : J × PuncturedInterval := (j, ⟨⟨t.val, hopen⟩, hhalf⟩)
  have he : (⟨arc d j t, (arc_mem_stars_iff d j t).mpr hhalf,
      (arc_mem_edges_iff d j t).mpr hopen⟩ : overlapSpace d) =
      (overlapHomeomorph d).symm p := Subtype.ext rfl
  rw [he, overlapHomotopyEquiv_apply, Homeomorph.apply_symm_apply]
  rfl

def normalizedOverlapMap : C(overlapSpace d, overlapSpace d') :=
  (RationalMayerVietoris.pieceMap (TopCat.ofHom (normalizedMap d d' ν edgeMap r h₀ h₁))
    (stars d ∩ edges d) (stars d' ∩ edges d') (fun _ h =>
      ⟨normalizedMap_stars d d' ν edgeMap r h₀ h₁ h.1,
        normalizedMap_edges d d' ν edgeMap r h₀ h₁ h.2⟩)).hom

lemma normalizedOverlapMap_code (x : overlapSpace d) :
    overlapHomotopyEquiv d' (normalizedOverlapMap d d' ν edgeMap r h₀ h₁ x) =
      signedDartMap edgeMap r (overlapHomotopyEquiv d x) := by
  obtain ⟨p, rfl⟩ := (overlapHomeomorph d).symm.surjective x
  let t : I := ⟨p.2.val.val, p.2.val.property.1.le, p.2.val.property.2.le⟩
  have ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := p.2.val.property
  have hh : (t : ℝ) ≠ 1 / 2 := p.2.property
  have he : (normalizedOverlapMap d d' ν edgeMap r h₀ h₁
      ((overlapHomeomorph d).symm p) : Space d') =
      arc d' (edgeMap p.1) (turn (r p.1) t) := by
    exact normalizedMap_arc d d' ν edgeMap r h₀ h₁ p.1 t
  have hs : overlapHomotopyEquiv d ((overlapHomeomorph d).symm p) =
      (p.1, if (t : ℝ) < 1 / 2 then 0 else 1) := by
    rw [overlapHomotopyEquiv_apply, Homeomorph.apply_symm_apply]
    rfl
  have ht' := (turn_mem_open (r p.1) t).mpr ht
  have hh' := (turn_ne_half (r p.1) t).mpr hh
  have hz : normalizedOverlapMap d d' ν edgeMap r h₀ h₁
      ((overlapHomeomorph d).symm p) =
      (⟨arc d' (edgeMap p.1) (turn (r p.1) t),
        (arc_mem_stars_iff d' _ _).mpr hh', (arc_mem_edges_iff d' _ _).mpr ht'⟩ :
          overlapSpace d') := Subtype.ext he
  rw [hz, overlap_code_arc d' _ _ ht' hh', hs]
  exact Prod.ext rfl (turn_side edgeMap r p.1 t hh)

/-- The overlap H₀ map is the actual finite pushforward of endpoint-labelled darts. -/
lemma normalizedOverlapMap_H0 :
    RationalHomology.map (normalizedOverlapMap d d' ν edgeMap r h₀ h₁) 0 ≫
      (overlapH0Iso d').hom = (overlapH0Iso d).hom ≫
        ModuleCat.ofHom (RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2)
          (signedDartMap edgeMap r)) := by
  apply RationalHomology.pointClass_hom_ext (overlapSpace d)
  intro x
  rw [← Category.assoc, RationalHomology.pointClass_map]
  rw [show overlapH0Iso d' = RationalHomology.homotopyEquivIso
    (overlapHomotopyEquiv d') 0 ≪≫ RationalHomology.zeroFiniteIso (J' × Fin 2) from rfl,
    equiv_point_coordinate]
  rw [← Category.assoc, show overlapH0Iso d = RationalHomology.homotopyEquivIso
    (overlapHomotopyEquiv d) 0 ≪≫ RationalHomology.zeroFiniteIso (J × Fin 2) from rfl,
    equiv_point_coordinate]
  rw [← ModuleCat.ofHom_comp, RationalHomology.finitePushforward_single]
  exact congrArg (fun k => ModuleCat.ofHom (RationalHomology.coordinateSingle _ k))
    (normalizedOverlapMap_code d d' ν edgeMap r h₀ h₁ x)

/-- Naturality for the same constructed map, expressed in the true MV coordinates. -/
theorem normalizedMap_deltaCoordinates (x : graphHomology d 1) :
    deltaCoordinates d' (RationalHomology.map (normalizedMap d d' ν edgeMap r h₀ h₁) 1 x) =
      RationalHomology.finitePushforward (J × Fin 2) (J' × Fin 2)
        (signedDartMap edgeMap r) (deltaCoordinates d x) := by
  have hnat := graphDelta_naturality d d' (normalizedMap d d' ν edgeMap r h₀ h₁)
    (normalizedMap_stars d d' ν edgeMap r h₀ h₁)
    (normalizedMap_edges d d' ν edgeMap r h₀ h₁)
  have hco := congrArg (fun k => k (graphDelta d x))
    (normalizedOverlapMap_H0 d d' ν edgeMap r h₀ h₁)
  have hn := congrArg (fun k => k x) hnat
  simp only [ModuleCat.comp_apply] at hn hco
  change (overlapH0Iso d').hom
    (graphDelta d' (RationalHomology.map (normalizedMap d d' ν edgeMap r h₀ h₁) 1 x)) = _
  rw [← hn]
  exact hco

end WP.Topology.RationalNativeGraph
