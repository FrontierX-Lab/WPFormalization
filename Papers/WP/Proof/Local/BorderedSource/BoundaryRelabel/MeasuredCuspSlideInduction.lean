import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredSameChamberSwap
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PantsGraphCuspSlides

/-! Compose measured changes of the original pants along the literal
finite native cusp-slide incidence path. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (st : Stable g n)

local notation "AmbientRef" => (W.typeData g n st).reference
local notation "AmbientPeripheral" => (W.typeData g n st).referencePeripheral
local notation "D₀" => (W.typeData g n st).pants
local notation "r" => pantsDimension g n

/-- The selected original cut has its actual cusp and physical half-edge
incidence, read with the same original labels in every intermediate cut. -/
def originalReferencePantsNativeDescriptor
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) : MulticurveCutData n (pantsDimension g n) :=
  let C : ActualReferencePantsCut R l D := actualReferencePantsCut R l P D
  cutData l.group C.classes C.injective C.simple C.disjoint
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)

local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D
local notation "V" l:max => Fin (native l D₀).components
local notation "F" => (J.typeSource g n st).family

/-- A local native, measure-preserving realization of each specified
cusp-side move extends to the full original boundary relabelling target. -/
theorem original_stable_boundary_relabel_of_measured_cusp_slides
    (l : SL2Lift (Deck (W.typeData g n st).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hStep : ∀ (D : ReferencePants AmbientRef AmbientPeripheral g) (u : Fin (native l D).components ≃ (V l)) (b : Incidence n r (V l)),
      cuspSlide (u ∘ multicurveIncidence (native l D)) b →
      ∃ (E : ReferencePants AmbientRef AmbientPeripheral g) (v : Fin (native l E).components ≃ (V l)),
        v ∘ multicurveIncidence (native l E) = b ∧
        ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
          ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure) :
    StableBoundaryRelabelTarget W J g n st := by
  classical
  by_cases hZero : r = 0
  · exact stable_boundary_relabel_of_zero_pantsDimension W J g n st hZero
  let k : Fin r := ⟨0,Nat.pos_of_ne_zero hZero⟩
  let C := actualReferencePantsCut AmbientRef l AmbientPeripheral D₀
  let hf := actual_reference_native_finite_area AmbientRef l
  let β := peripheralCuspClassEquiv (AmbientRef).val l AmbientPeripheral
  have hConn : (native l D₀).ConnectedWithin Finset.univ :=
    cut_connected l.group C.classes C.injective C.simple C.disjoint hf β
  have hTri (v : V l) : (native l D₀).boundaryCount v = 3 :=
    (actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple C.disjoint hf β
      st rfl C.component_count C.component_topology v).1
  have reach :
      ∀ b : Incidence n r (V l), Relation.ReflTransGen cuspSlide (multicurveIncidence (native l D₀)) b →
      ∃ (D : ReferencePants AmbientRef AmbientPeripheral g) (u : Fin (native l D).components ≃ (V l)),
        u ∘ multicurveIncidence (native l D) = b ∧
        ∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i),
          ∃ C : MeasurablePhysicalFNCoordinates D L, C.measure = BorderedWP.markedFNMeasure ((F).coordinates L hL) := by
    intro b hPath
    induction hPath with
    | refl =>
      exact ⟨D₀,Equiv.refl _,rfl,fun L hL => ⟨MeasurablePhysicalFNCoordinates.ofClassical ((F).coordinates L hL),rfl⟩⟩
    | @tail b c _ hNext ih =>
      obtain ⟨D,u,hu,hMeasure⟩ := ih
      rw [←hu] at hNext
      obtain ⟨E,v,hv,hCarry⟩ := hStep D u c hNext
      refine ⟨E,v,hv,fun L hL => ?_⟩
      obtain ⟨C₀,hC₀⟩ := hMeasure L hL
      obtain ⟨C₁,hChange⟩ := hCarry L C₀
      exact ⟨C₁,hChange.symm.trans hC₀⟩
  apply stable_boundary_relabel_of_transpositions W J g n st
  intro L hL i j hij
  obtain ⟨b,hPath,hSame⟩ := finite_cusp_slides_of_trivalent_connected_cut (native l D₀) hConn hTri i j hij
  obtain ⟨D,u,hu,hMeasure⟩ := reach b hPath
  obtain ⟨C₀,hC₀⟩ := hMeasure L hL
  obtain ⟨C₁,hC₁⟩ := hMeasure (L ∘ Equiv.swap i j) (fun a => hL (Equiv.swap i j a))
  have hCo : (native l D).cuspVertex i = (native l D).cuspVertex j := by
    apply u.injective
    exact (congrFun hu (.inl i)).trans (hSame.trans (congrFun hu (.inl j)).symm)
  let C' := actualReferencePantsCut AmbientRef l AmbientPeripheral D
  let d := componentEquiv l.group C'.classes C'.injective C'.simple C'.disjoint hf β
  have hCusp : cuspVertex l.group (orderedCut l.group C'.classes) (β i) =
      cuspVertex l.group (orderedCut l.group C'.classes) (β j) := d.injective hCo
  exact original_measured_stable_boundary_transposition_same_pants W J g n st l D i j hij k
    hCusp L hL C₀ C₁ hC₀ hC₁

#print axioms original_stable_boundary_relabel_of_measured_cusp_slides

end WP.V5.BoundaryRelabelProposal
