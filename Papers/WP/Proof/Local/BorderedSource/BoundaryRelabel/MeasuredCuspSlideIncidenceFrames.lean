import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuspSlideInduction

/-! The complete native routing allows each physical replacement axis
its own actual representative orientation. -/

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

/-- Read each actual unoriented cuff with either naming of its two
half-edges. The original cusp labels always keep their own indices. -/
def reorientPantsIncidence {n rank : ℕ} {V : Type*}
    (A : Incidence n rank V) (s : Fin rank → Bool) : Incidence n rank V
  | .inl i => A (.inl i)
  | .inr (e,j) => A (.inr (e,if s e then j.rev else j))

/-- Restore the original actual half-edge indices by applying the same
edge orientations twice. -/
theorem reorientPantsIncidence_twice {n rank : ℕ} {V : Type*}
    (A : Incidence n rank V) (s : Fin rank → Bool) :
    reorientPantsIncidence (reorientPantsIncidence A s) s = A := by
  funext x
  rcases x with i | ⟨e,j⟩
  · rfl
  · by_cases h : s e <;> simp [reorientPantsIncidence,h]

local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D
local notation "V" l:max => Fin (native l D₀).components
local notation "F" => (J.typeSource g n st).family

/-- Realizing each native cusp-side move with the same measure gives
the physical marked relabeling and its measure equality for each swap. -/
theorem original_marked_boundary_swap_of_measured_cusp_slides_with_frames
    (l : SL2Lift (Deck (W.typeData g n st).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hStep : ∀ (D : ReferencePants AmbientRef AmbientPeripheral g) (u : Fin (native l D).components ≃ (V l))
      (s : Fin r → Bool) (b : Incidence n r (V l)),
      cuspSlide (reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s) b →
      ∃ (E : ReferencePants AmbientRef AmbientPeripheral g) (v : Fin (native l E).components ≃ (V l))
        (t : Fin r → Bool),
        reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
        ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
          ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (i j : Fin n) (hij : i ≠ j) :
    ∃ a : PeripheralRelabelling AmbientPeripheral (Equiv.swap i j),
      MeasurePreserving (a.markedHomeomorph AmbientPeripheral L)
        (BorderedWP.markedFNMeasure ((F).coordinates L hL))
        (BorderedWP.markedFNMeasure ((F).coordinates (L ∘ Equiv.swap i j)
          (fun k => hL (Equiv.swap i j k)))) := by
  classical
  by_cases hZero : r = 0
  · exact marked_boundary_relabel_of_zero_pantsDimension W J g n st hZero L hL (Equiv.swap i j)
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
      ∃ (D : ReferencePants AmbientRef AmbientPeripheral g) (u : Fin (native l D).components ≃ (V l))
        (s : Fin r → Bool),
        reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s = b ∧
        ∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i),
          ∃ C : MeasurablePhysicalFNCoordinates D L, C.measure = BorderedWP.markedFNMeasure ((F).coordinates L hL) := by
    intro b hPath
    induction hPath with
    | refl =>
      refine ⟨D₀,Equiv.refl _,fun _ => false,?_,fun L hL =>
        ⟨MeasurablePhysicalFNCoordinates.ofClassical ((F).coordinates L hL),rfl⟩⟩
      funext x
      rcases x with x | ⟨e,j⟩ <;> rfl
    | @tail b c _ hNext ih =>
      obtain ⟨D,u,s,hu,hMeasure⟩ := ih
      rw [←hu] at hNext
      obtain ⟨E,v,t,hv,hCarry⟩ := hStep D u s c hNext
      refine ⟨E,v,t,hv,fun L hL => ?_⟩
      obtain ⟨C₀,hC₀⟩ := hMeasure L hL
      obtain ⟨C₁,hChange⟩ := hCarry L C₀
      exact ⟨C₁,hChange.symm.trans hC₀⟩
  obtain ⟨b,hPath,hSame⟩ := finite_cusp_slides_of_trivalent_connected_cut (native l D₀) hConn hTri i j hij
  obtain ⟨D,u,s,hu,hMeasure⟩ := reach b hPath
  obtain ⟨C₀,hC₀⟩ := hMeasure L hL
  obtain ⟨C₁,hC₁⟩ := hMeasure (L ∘ Equiv.swap i j) (fun a => hL (Equiv.swap i j a))
  have hCo : (native l D).cuspVertex i = (native l D).cuspVertex j := by
    apply u.injective
    exact (congrFun hu (.inl i)).trans (hSame.trans (congrFun hu (.inl j)).symm)
  let C' := actualReferencePantsCut AmbientRef l AmbientPeripheral D
  let d := componentEquiv l.group C'.classes C'.injective C'.simple C'.disjoint hf β
  have hCusp : cuspVertex l.group (orderedCut l.group C'.classes) (β i) =
      cuspVertex l.group (orderedCut l.group C'.classes) (β j) := d.injective hCo
  exact original_measured_marked_boundary_transposition_same_pants W J g n st l D i j hij k
    hCusp L hL C₀ C₁ hC₀ hC₁

/-- A local native, measure-preserving realization of each specified
cusp-side move extends to the full original boundary relabelling target. -/
theorem original_stable_boundary_relabel_of_measured_cusp_slides_with_frames
    (l : SL2Lift (Deck (W.typeData g n st).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hStep : ∀ (D : ReferencePants AmbientRef AmbientPeripheral g) (u : Fin (native l D).components ≃ (V l))
      (s : Fin r → Bool) (b : Incidence n r (V l)),
      cuspSlide (reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s) b →
      ∃ (E : ReferencePants AmbientRef AmbientPeripheral g) (v : Fin (native l E).components ≃ (V l))
        (t : Fin r → Bool),
        reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
        ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
          ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure) :
    StableBoundaryRelabelTarget W J g n st := by
  apply stable_boundary_relabel_of_transpositions W J g n st
  intro L hL i j hij
  obtain ⟨rel, hr⟩ := original_marked_boundary_swap_of_measured_cusp_slides_with_frames
    W J st l hStep L hL i j hij
  exact stable_boundary_relabel_of_marked_transport W J g n st L hL (Equiv.swap i j) rel hr

#print axioms original_stable_boundary_relabel_of_measured_cusp_slides_with_frames

end WP.V5.BoundaryRelabelProposal
