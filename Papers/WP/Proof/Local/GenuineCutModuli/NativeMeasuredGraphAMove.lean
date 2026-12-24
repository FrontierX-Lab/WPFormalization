import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStableBoundaryRelabel
import Papers.WP.Proof.Local.GenuineCutModuli.PantsSpanningTreeCut

/-! Measured original elementary A-moves of a full pants graph retain the
literal framed incidence and every original marked boundary-length measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral
local notation "r" => pantsDimension g n
local notation "D₀" => (W.typeData g n st).pants
local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D

include J in
/-- Either exterior slot may be a named cusp or a named side of another
original cuff. The same chart change works for every original length face. -/
theorem original_native_measured_pants_graph_aMove_with_frames
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g)
    (u : Fin (native l D).components ≃ Fin (native l D₀).components)
    (s : Fin r → Bool) (b : Incidence n r (Fin (native l D₀).components))
    (h : pantsGraphAMove (reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s) b) :
    ∃ (E : ReferencePants R P g) (v : Fin (native l E).components ≃ Fin (native l D₀).components)
      (t : Fin r → Bool),
      reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
      ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
        ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure := by
  obtain ⟨e,p,q,hp,hq,hNe,hP,hQ,hInc⟩ :=
    pantsGraphAMove_in_original_physical_slots (u ∘ multicurveIncidence (native l D)) s b h
  exact original_native_measured_slot_exchange_with_frames W J st l D u s b
    e p q hp hq hNe hP hQ hInc

include J in
/-- A finite prescribed incidence move chain is realized by actual original
pants with the same marked measures on all mixed boundary-length faces. -/
theorem original_native_measured_pants_graph_amoves_with_frames
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g)
    (u : Fin (native l D).components ≃ Fin (native l D₀).components)
    (s : Fin r → Bool) (b : Incidence n r (Fin (native l D₀).components))
    (h : Relation.ReflTransGen pantsGraphAMove
      (reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s) b) :
    ∃ (E : ReferencePants R P g) (v : Fin (native l E).components ≃ Fin (native l D₀).components)
      (t : Fin r → Bool),
      reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
      ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
        ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure := by
  induction h with
  | refl => exact ⟨D,u,s,rfl,fun _ C₀ => ⟨C₀,rfl⟩⟩
  | tail _ hMove ih =>
    obtain ⟨E,v,t,hInc,hMeasure⟩ := ih
    rw [← hInc] at hMove
    obtain ⟨F,w,q,hEnd,hNext⟩ := original_native_measured_pants_graph_aMove_with_frames
      W J st l E v t _ hMove
    refine ⟨F,w,q,hEnd,fun L C₀ => ?_⟩
    obtain ⟨C₁,h₁⟩ := hMeasure L C₀
    obtain ⟨C₂,h₂⟩ := hNext L C₁
    exact ⟨C₂,h₁.trans h₂⟩


include J in
/-- Starting on the actual complete WP source, each finite graph move
chain supplies a physical chart carrying the original full marked measure. -/
theorem original_complete_measured_pants_graph_amoves
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (b : Incidence n r (Fin (native l D₀).components))
    (h : Relation.ReflTransGen pantsGraphAMove (multicurveIncidence (native l D₀)) b) :
    ∃ (E : ReferencePants R P g) (v : Fin (native l E).components ≃ Fin (native l D₀).components)
      (t : Fin r → Bool) (C : MeasurablePhysicalFNCoordinates E (fun _ => 0)),
      reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
      C.measure.map ((J.typeSource g n st).family.zero.marked) = markedFNMeasure (W.typeData g n st).fn := by
  let F := (J.typeSource g n st).family
  let C₀ := F.coordinates (fun _ => 0) (by intro _; rfl)
  have hStart : reorientPantsIncidence (Equiv.refl _ ∘ multicurveIncidence (native l D₀))
      (fun _ => false) = multicurveIncidence (native l D₀) := by
    funext x
    rcases x with x | ⟨e,j⟩ <;> rfl
  obtain ⟨E,v,t,hInc,hMeasure⟩ := original_native_measured_pants_graph_amoves_with_frames
    W J st l D₀ (Equiv.refl _) (fun _ => false) b (hStart.symm ▸ h)
  obtain ⟨C,hM⟩ := hMeasure (fun _ => 0) (MeasurablePhysicalFNCoordinates.ofClassical C₀)
  refine ⟨E,v,t,C,hInc,?_⟩
  change C.measure.map F.zero.marked = markedFNMeasure (W.typeData g n st).fn
  rw [← hM]
  change ((positiveCoordinateMeasure g n).map C₀.chart.symm).map F.zero.marked =
    (positiveCoordinateMeasure g n).map (W.typeData g n st).fn.chart.symm
  rw [Measure.map_map F.zero.marked.continuous.measurable C₀.chart.symm.continuous.measurable]
  congr 1
  funext x
  apply (W.typeData g n st).fn.chart.injective
  change (W.typeData g n st).fn.chart (F.zero.marked (C₀.chart.symm x)) =
    (W.typeData g n st).fn.chart ((W.typeData g n st).fn.chart.symm x)
  rw [← F.zero_coordinates,C₀.chart.apply_symm_apply,Homeomorph.apply_symm_apply]

end WP.V5.BoundaryRelabelProposal
