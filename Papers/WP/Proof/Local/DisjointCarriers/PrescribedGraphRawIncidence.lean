import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawSideCatalog
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphSeamIncidence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers

/-! Incidence for the original ordered tuple on the raw lift of the very same
prescribed cofinite parent. The index of an edge survives intact, and the two
distinct signed sides fix its permutation in the original catalog. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.WordMinimum GraphSeam
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {r : ℕ} (cut : Fin r → PSLAxis Γ)

local notation "K" => orderedCut l.group (prescribedNativeTuple Γ l cut)
local notation "κ" => prescribedNativeTuple Γ l cut
local notation "Q" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l

omit [DiscreteTopology l.group] in
/-- The catalog's original chosen representative has this actual lifted
native line after one deck translate. -/
theorem prescribedNativeTuple_lift_range (e : Fin r) :
    ∃ d : l.group, FiniteCut.axisLift l.group (κ e) d = range (cut e).axis := by
  let a := Classes.representative l.group (κ e)
  let b := nativePrimitiveAxis Γ l (cut e)
  have hRel : conjugateOrInverse a.deck b.deck :=
    (Classes.class_eq_iff l.group a b).mp (Classes.class_representative l.group (κ e))
  let g := (deckEquiv l.group).symm a.deck
  let k := (deckEquiv l.group).symm b.deck
  have hgb : b.deck = deckEquiv l.group k := ((deckEquiv l.group).apply_symm_apply b.deck).symm
  have hga : a.deck = deckEquiv l.group g := ((deckEquiv l.group).apply_symm_apply a.deck).symm
  have hg (t : ℝ) : (g : SL(2,ℝ)) • a.axis t = a.axis (t + a.period) := by
    have h := a.translates t
    rw [hga,deckEquiv_apply] at h
    exact h
  have hb (t : ℝ) : (k : SL(2,ℝ)) • b.axis t = b.axis (t + b.period) := by
    have h := b.translates t
    rw [hgb,deckEquiv_apply] at h
    exact h
  have hk := representedAxis_hyperbolic l.group b k hgb
  have hBR := range_axis_eq k hk b.axis b.isometry b.period b.period_pos hb
  obtain ⟨d,hd⟩ := conjugateOrInverse_pullback l.group hRel
  have hCmp (m : SL(2,ℝ)) (a' : ℝ → ℍ) (hI : Isometry a')
      (hT : ∀ t, m • a' t = a' (t + a.period))
      (hM : (k : SL(2,ℝ)) = (d : SL(2,ℝ)) * m * (d : SL(2,ℝ))⁻¹) :
      (fun z : ℍ => d • z) '' range a' = range b.axis := by
    rw [← range_comp]
    apply Eq.trans (range_axis_eq k hk _ ((isometry_smul ℍ (d : SL(2,ℝ))).comp hI)
      a.period a.period_pos ?_) hBR.symm
    intro t
    change (k : SL(2,ℝ)) • ((d : SL(2,ℝ)) • a' t) =
      (d : SL(2,ℝ)) • a' (t + a.period)
    rw [hM,mul_smul,mul_smul,inv_smul_smul,hT]
  refine ⟨d,?_⟩
  change (fun z : ℍ => d • z) '' range a.axis = range b.axis
  rcases hd with hd | hd
  · exact hCmp g a.axis a.isometry hg (congrArg Subtype.val hd)
  · have hI : Isometry (fun t : ℝ => a.axis (-t)) := a.isometry.comp
      (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    simpa only [WP.Geometry.HyperbolicModel.Axial.Uniqueness.Quotient.range_reverse] using
      hCmp ((g : SL(2,ℝ))⁻¹) (fun t => a.axis (-t)) hI
        (inverse_axis_translates g a.axis a.period hg) (congrArg Subtype.val hd)

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- The coherent lift's quotient homeomorphism restricts on the original
open complements of the exact ordered cut. -/
def prescribedNativeComplementHomeomorph :
    GlobalFactory.complement l.group K ≃ₜ DownstairsPoint Γ cut := by
  refine (Q).subtype ?_
  intro p
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group p
  change z ∈ FiniteCut.cutOpen l.group K ↔ z ∈ CutTree.cutOpen Γ cut
  rw [prescribedNativeTuple_cutOpen]

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- Raw and effective labels are the connected components of homeomorphic
original open complements. -/
def prescribedNativeDownstairsVertexEquiv :
    GlobalFactory.Components l.group K ≃ DownstairsVertex Γ cut where
  toFun := (prescribedNativeComplementHomeomorph Γ l cut).continuous.connectedComponentsMap
  invFun := (prescribedNativeComplementHomeomorph Γ l cut).symm.continuous.connectedComponentsMap
  left_inv v := by
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe v
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,
      Homeomorph.symm_apply_apply]
  right_inv v := by
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe v
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,
      Homeomorph.apply_symm_apply]

theorem prescribedNativeDownstairsVertexEquiv_factoryVertex (c : Vertex Γ cut) {z : ℍ}
    (hz : z ∈ componentRegion Γ cut c) (hzRaw : z ∈ FiniteCut.cutOpen l.group K) :
    prescribedNativeDownstairsVertexEquiv Γ l cut (factoryVertex l.group K z hzRaw) =
      downstairsComponent Γ cut c := by
  rw [← hz.2]
  rfl

namespace PrescribedGraphFrames

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

/-- Each original seam identifies the two actual signed raw sides of its
own ordered cut. The sign distinction is upstairs, so loops retain the two
separate formal sides and parallel edges retain their original indices. -/
theorem prescribedRawCut_sideVertex (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j))) :
    ∃ flip : Fin r → Bool, ∀ e j,
      prescribedNativeDownstairsVertexEquiv Γ l cut
        (sideVertex l.group κ hi hs hd (e,if flip e then j.rev else j)) =
          downstairsComponent Γ cut (C (D.edgeVertex (e,j))) := by
  have hSides (e : Fin r) : ∃ a b : Fin 2, a ≠ b ∧
      prescribedNativeDownstairsVertexEquiv Γ l cut (sideVertex l.group κ hi hs hd (e,a)) =
        downstairsComponent Γ cut (C (D.edgeVertex (e,0))) ∧
      prescribedNativeDownstairsVertexEquiv Γ l cut (sideVertex l.group κ hi hs hd (e,b)) =
        downstairsComponent Γ cut (C (D.edgeVertex (e,1))) := by
    let g := F.forwardParentDeck q Γ hDeck e
    let c₀ := componentAction Γ cut g (C (D.edgeVertex (e,0)))
    let c₁ := C (D.edgeVertex (e,1))
    obtain ⟨hne,hFront0,hFront1,_⟩ := F.forward_cut_chambers_adjacent q Γ cut hDeck hConnect hAxis C hCh e
    obtain ⟨d,hL⟩ := prescribedNativeTuple_lift_range Γ l cut e
    obtain ⟨z₀,hz₀⟩ := componentRegion_nonempty Γ cut c₀
    obtain ⟨z₁,hz₁⟩ := componentRegion_nonempty Γ cut c₁
    have hz0 : z₀ ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz₀.1
    have hz1 : z₁ ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz₁.1
    have hZ0 := prescribedNativeTuple_chamber_eq Γ l cut c₀ hz₀
    have hZ1 := prescribedNativeTuple_chamber_eq Γ l cut c₁ hz₁
    have hFr (c : Vertex Γ cut) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group K)
        (hZ : FiniteCut.cutComponent l.group K z = componentRegion Γ cut c) :
        frontier (FiniteCut.pieceDomain l.group K z) = frontier (componentRegion Γ cut c) := by
      let U := componentRegion Γ cut c
      have hOpen := componentRegion_isOpen Γ cut c
      have hInterior : interior (closure U) = U := by
        change interior (closure (componentRegion Γ cut c)) = componentRegion Γ cut c
        rw [← hZ]
        exact FiniteCut.pieceDomain_interior_eq_component l.group K z hz
      change frontier (closure (FiniteCut.cutComponent l.group K z)) = frontier U
      rw [hZ]
      change closure (closure U) \ interior (closure U) = closure U \ interior U
      rw [closure_closure,hInterior,hOpen.interior_eq]
    have hL0 : FiniteCut.axisLift l.group (κ e) d ⊆ frontier (FiniteCut.pieceDomain l.group K z₀) := by
      rw [hL,hFr c₀ z₀ hz0 hZ0]
      exact hFront0
    have hL1 : FiniteCut.axisLift l.group (κ e) d ⊆ frontier (FiniteCut.pieceDomain l.group K z₁) := by
      rw [hL,hFr c₁ z₁ hz1 hZ1]
      exact hFront1
    let a := finTwoEquiv.symm (FiniteCut.cutLiftSide l.group z₀ (κ e) d)
    let b := finTwoEquiv.symm (FiniteCut.cutLiftSide l.group z₁ (κ e) d)
    have hab : a ≠ b := by
      intro he
      have hSigns := finTwoEquiv.symm.injective he
      have hCut := cutComponent_eq_of_common_signed_lift l.group K
        (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
        z₀ z₁ hz0 hz1 (κ e) (orderedCutEquiv l.group κ hi e).property d hL0 hL1 hSigns
      exact hne (componentRegion_injective Γ cut (hZ0.symm.trans (hCut.trans hZ1)))
    refine ⟨a,b,hab,?_,?_⟩
    · rw [show sideVertex l.group κ hi hs hd (e,a) = factoryVertex l.group K z₀ hz0 from
        original_sideVertex_of_lift l.group κ hi hs hd e d z₀ hz0 hL0,
        prescribedNativeDownstairsVertexEquiv_factoryVertex Γ l cut c₀ hz₀ hz0]
      exact ((Classical.downstairs_component_orbit Γ cut hSimple
        (C (D.edgeVertex (e,0))) c₀).mpr ⟨g,rfl⟩).symm
    · rw [show sideVertex l.group κ hi hs hd (e,b) = factoryVertex l.group K z₁ hz1 from
        original_sideVertex_of_lift l.group κ hi hs hd e d z₁ hz1 hL1,
        prescribedNativeDownstairsVertexEquiv_factoryVertex Γ l cut c₁ hz₁ hz1]
  choose a b hab ha hb using hSides
  refine ⟨fun e => decide (a e = 1),?_⟩
  intro e j
  have hPair : (a e = 0 ∧ b e = 1) ∨ (a e = 1 ∧ b e = 0) := by
    have h := hab e
    omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hPair with ⟨a0,b1⟩ | ⟨a1,b0⟩ <;> rcases hj with rfl | rfl
  · simpa [a0] using ha e
  · simpa [b1,a0] using hb e
  · simpa [a1,show (0 : Fin 2).rev = 1 by decide] using ha e
  · simpa [b0,a1,show (1 : Fin 2).rev = 0 by decide] using hb e

/-- Prescribed labels and actual raw cut-data labels index the same
components. This fixes the vertex map before comparing any edge. -/
def prescribedRawCutVertexEquiv_of_child_atlas
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    Fin D.components ≃ Fin (cutData l.group κ hi hs hd hf β).components :=
  (F.prescribedDownstairsVertexEquiv_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas hSimple root C hCh).trans
    ((prescribedNativeDownstairsVertexEquiv Γ l cut).symm.trans
      (componentEquiv l.group κ hi hs hd hf β))


/-- Prescribed labels and actual raw cut-data labels index the same
components. This fixes the vertex map before comparing any edge. -/
def prescribedRawCutVertexEquiv
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    Fin D.components ≃ Fin (cutData l.group κ hi hs hd hf β).components :=
  F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root C hCh hi hs hd hf β

def prescribedRawCutVertexEquiv_of_original_children
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    Fin D.components ≃ Fin (cutData l.group κ hi hs hd hf β).components :=
  F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes
    (original_childCuffAtlas (ρ := ρ)) root C hCh hi hs hd hf β

/-- The vertex index identifies the original raw piece at every point
of the same prescribed chamber. -/
theorem prescribedRawCutVertexEquiv_factoryVertex_of_child_atlas
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (i : Fin D.components) {z : ℍ} (hz : z ∈ componentRegion Γ cut (C i))
    (hzRaw : z ∈ FiniteCut.cutOpen l.group K) :
    F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
      C hCh hi hs hd hf β i =
      componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group K z hzRaw) := by
  let N := prescribedNativeDownstairsVertexEquiv Γ l cut
  let A := componentEquiv l.group κ hi hs hd hf β
  change A (N.symm (downstairsComponent Γ cut (C i))) =
    A (factoryVertex l.group K z hzRaw)
  rw [← prescribedNativeDownstairsVertexEquiv_factoryVertex Γ l cut (C i) hz hzRaw,
    N.symm_apply_apply]


/-- The vertex index identifies the original raw piece at every point
of the same prescribed chamber. -/
theorem prescribedRawCutVertexEquiv_factoryVertex
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (i : Fin D.components) {z : ℍ} (hz : z ∈ componentRegion Γ cut (C i))
    (hzRaw : z ∈ FiniteCut.cutOpen l.group K) :
    F.prescribedRawCutVertexEquiv Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
      C hCh hi hs hd hf β i =
      componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group K z hzRaw) :=
  F.prescribedRawCutVertexEquiv_factoryVertex_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root C hCh hi hs hd hf β i hz hzRaw

theorem prescribedRawCutVertexEquiv_factoryVertex_of_original_children
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (i : Fin D.components) {z : ℍ} (hz : z ∈ componentRegion Γ cut (C i))
    (hzRaw : z ∈ FiniteCut.cutOpen l.group K) :
    F.prescribedRawCutVertexEquiv_of_original_children Γ l cut q hSimple hDeck hConnect hAxes root
      C hCh hi hs hd hf β i =
      componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group K z hzRaw) :=
  F.prescribedRawCutVertexEquiv_factoryVertex_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes
    (original_childCuffAtlas (ρ := ρ)) root C hCh hi hs hd hf β i hz hzRaw

/-- The `edge_eq` field for the original ordered cut-data isomorphism,
using the same vertex map available for genus and cusp identification. -/
theorem prescribedRawCut_edge_eq_of_child_atlas
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    ∃ flip : Fin r → Bool, ∀ e j,
      F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
        C hCh hi hs hd hf β (D.edgeVertex (e,j)) =
      (cutData l.group κ hi hs hd hf β).edgeVertex (e,if flip e then j.rev else j) := by
  obtain ⟨flip,hFlip⟩ :=
    F.prescribedRawCut_sideVertex Γ l cut q hSimple hDeck hConnect hAxis C hCh hi hs hd
  let N := prescribedNativeDownstairsVertexEquiv Γ l cut
  let A := componentEquiv l.group κ hi hs hd hf β
  refine ⟨flip,?_⟩
  intro e j
  change A (N.symm (downstairsComponent Γ cut (C (D.edgeVertex (e,j))))) =
    A (sideVertex l.group κ hi hs hd (e,if flip e then j.rev else j))
  rw [← hFlip e j,N.symm_apply_apply]

/-- The `edge_eq` field for the original ordered cut-data isomorphism,
using the same vertex map available for genus and cusp identification. -/
theorem prescribedRawCut_edge_eq
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    ∃ flip : Fin r → Bool, ∀ e j,
      F.prescribedRawCutVertexEquiv Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
        C hCh hi hs hd hf β (D.edgeVertex (e,j)) =
      (cutData l.group κ hi hs hd hf β).edgeVertex (e,if flip e then j.rev else j) :=
  F.prescribedRawCut_edge_eq_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxis hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root C hCh hi hs hd hf β

theorem prescribedRawCut_edge_eq_of_original_children
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    ∃ flip : Fin r → Bool, ∀ e j,
      F.prescribedRawCutVertexEquiv_of_original_children Γ l cut q hSimple hDeck hConnect hAxes root
        C hCh hi hs hd hf β (D.edgeVertex (e,j)) =
      (cutData l.group κ hi hs hd hf β).edgeVertex (e,if flip e then j.rev else j) :=
  F.prescribedRawCut_edge_eq_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxis hAxes
    (original_childCuffAtlas (ρ := ρ)) root C hCh hi hs hd hf β

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
