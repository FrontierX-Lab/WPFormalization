import Papers.WP.Proof.Local.BorderedSource.ActualCutJordanReadout
import Papers.WP.Proof.Local.BorderedSource.ActualCutMarkedOrbit
import Papers.WP.Proof.Local.BorderedSource.MarkedPrescribedCut
import Papers.WP.Proof.Local.BorderedSource.MarkedCuffAvoidance
import Papers.WP.Proof.Local.BorderedSource.ReferenceCutCover

/-! The physical Q.7 partition, on each prescribed positive boundary slice,
selects one actual oriented label-preserving marking orbit. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.BasedCarrier
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Spectral (carrierBoundaryLengths)

universe u v

variable {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {L : Fin 1 → ℝ} (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))

local notation "Q" => FilledPoint l.group
local notation "e₀" => peripheralCuspClassEquiv R.val l P
local notation "root" => newPoint l.group (e₀ (Fin.last k))
local notation "T" => {p : Q // p ≠ root}
local notation "Γ" => BorderedWP.markedImage ρ
local notation "refE" => markedReferenceDeckEquiv ρ
local notation "cuff" => refE (P.generator (Fin.last k))
local notation "cut(" a ")" => (fun _ : Fin 1 => a)

theorem actual_marked_cut_word_orbit_of_eq_opposite_cusp_partition
    (hL : ∀ i, 0 < L i) (M : WP.V5.Local.WPSource.GeometricMarkingGroup P)
    (D : T ≃ₜ ℂ) (a b : PSLAxis Γ)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hAvoidA : axisSet (cuff : PSL2) ⊆ cutOpen Γ cut(a))
    (hAvoidB : axisSet (cuff : PSL2) ⊆ cutOpen Γ cut(b))
    (rA : CutPoint Γ cut(a)) (hrA : rA.val ∈ axisSet (cuff : PSL2))
    (rB : CutPoint Γ cut(b)) (hrB : rB.val ∈ axisSet (cuff : PSL2))
    (vA : Vertex Γ cut(a)) (vB : Vertex Γ cut(b))
    (hA : downstairsComponent Γ cut(a) vA ≠ downstairsComponent Γ cut(a) (ConnectedComponents.mk rA))
    (hB : downstairsComponent Γ cut(b) vB ≠ downstairsComponent Γ cut(b) (ConnectedComponents.mk rB))
    (hLabels : ∀ j : Fin k,
      downstairsComponent Γ cut(a) (cuspVertex Γ cut(a) (markedCuspPeripherals hL ρ) j) =
        downstairsComponent Γ cut(a) vA ↔
      downstairsComponent Γ cut(b) (cuspVertex Γ cut(b) (markedCuspPeripherals hL ρ) j) =
        downstairsComponent Γ cut(b) vB) :
    ∃ d : M.geometricAut, pslConjugateOrInverse (d.val ((refE).symm a.deck)) ((refE).symm b.deck) := by
  obtain ⟨W,_,hW⟩ := ρ.property.marking
  have hExtend : ∀ (d : Deck R.val) (z : ℍ), W (d • z) = refE d • W z := hW
  let H := (liftHomeomorph R.val l).trans (markedOrbitHomeomorph refE W hExtend)
  obtain ⟨A,J₁,hJ₁,hInsideA,_⟩ := actual_reference_axis_jordan_disk P l H D a ha
  obtain ⟨B,J₂,hJ₂,hInsideB,_⟩ := actual_reference_axis_jordan_disk P l H D b hb
  obtain ⟨cA,qA,_,hAllA,_,hUniqueA,hReadA⟩ :=
    marked_cut_jordan_shores_of_reference_chart P l hL ρ a ha hAvoidA W hExtend (D.trans J₁) hJ₁
  obtain ⟨cB,qB,_,hAllB,_,hUniqueB,hReadB⟩ :=
    marked_cut_jordan_shores_of_reference_chart P l hL ρ b hb hAvoidB W hExtend (D.trans J₂) hJ₂
  have hVA : downstairsComponent Γ cut(a) vA = downstairsComponent Γ cut(a) cA :=
    hUniqueA vA (fun he => hA (he.trans (hAllA rA hrA).symm))
  have hVB : downstairsComponent Γ cut(b) vB = downstairsComponent Γ cut(b) cB :=
    hUniqueB vB (fun he => hB (he.trans (hAllB rB hrB).symm))
  apply actual_marked_axis_word_orbit_of_matching_reference_shores P l ρ M W hExtend D a b A B
  intro i
  rw [hInsideA,hInsideB]
  have hP : downstairsComponent Γ cut(a) (cuspVertex Γ cut(a) (markedCuspPeripherals hL ρ) i) =
      downstairsComponent Γ cut(a) cA ↔
      downstairsComponent Γ cut(b) (cuspVertex Γ cut(b) (markedCuspPeripherals hL ρ) i) =
      downstairsComponent Γ cut(b) cB := by simpa only [hVA,hVB] using hLabels i
  have hRead : ‖(D.trans J₁) (labelInPlane P l i)‖ < 1 ↔ ‖(D.trans J₂) (labelInPlane P l i)‖ < 1 :=
    (hReadA i).trans (hP.trans (hReadB i).symm)
  simpa only [mem_preimage,mem_ball,dist_zero_right,Homeomorph.trans_apply] using hRead

/-- One fixed reference word represents every physical simple interior
primitive with this exact non-cuff cusp split, in every positive fibre.
The actual point on the fixed curve cover has the original moduli point,
physical length and unoriented holonomy. -/
theorem actual_fixed_positive_cap_orbit_and_cover
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0)
    (M : WP.V5.Local.WPSource.GeometricMarkingGroup P)
    (S : Finset (Fin k)) (hCard : 2 ≤ S.card) (hProper : S.card < k) :
    ∃ a : PSLAxis R.val,
      ∀ (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i)
        (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
        (l' : SL2Lift (Deck (BorderedWP.markedImage ρ)))
        [DiscreteTopology l'.group] [IsCancelSMul l'.group ℍ]
        (_Act : BorderedWP.InversePrecompositionAction P (carrierBoundaryLengths k L) M)
        {B : BorderedGeometry.{u,v}}
        (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
        (γ : B.curves.Primitive) (_hs : SimpleTrace B γ)
        (_hInt : B.curves.trace γ ⊆ intrinsicInterior B),
      let Γ' := BorderedWP.markedImage ρ
      let b := C.markedAxisEquiv.symm (B.curves.representative γ)
      ∀ (v : Vertex Γ' cut(b)) (r : CutPoint Γ' cut(b)),
      r.val ∈ axisSet (markedReferenceDeckEquiv ρ (P.generator (Fin.last k)) : PSL2) →
      downstairsComponent Γ' cut(b) v ≠ downstairsComponent Γ' cut(b) (ConnectedComponents.mk r) →
      (∀ j : Fin k, j ∈ S ↔
        downstairsComponent Γ' cut(b) (cuspVertex Γ' cut(b) (markedCuspPeripherals hL ρ) j) =
          downstairsComponent Γ' cut(b) v) →
      (∃ d : M.geometricAut, pslConjugateOrInverse (d.val a.deck) (primitiveReferenceWord ρ C γ)) ∧
      ∃ σ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L),
        referenceCutForget a.deck (referenceCutPoint a.deck σ) = BorderedWP.toModuli ρ ∧
        referenceCutLength a.deck (referenceCutPoint a.deck σ) = B.curves.length γ ∧
        ∃ d : Deck Γ',
          (b.deck : PSL2) = (d : PSL2) * σ.val.hom a.deck * (d : PSL2)⁻¹ ∨
          (b.deck : PSL2) = (d : PSL2) * (σ.val.hom a.deck)⁻¹ * (d : PSL2)⁻¹ := by
  classical
  obtain ⟨a,ha⟩ := actual_fixed_reference_word_for_marked_label_subset P l hCap hf hg S hCard hProper
  obtain ⟨D,_,_⟩ := actual_reference_marked_loop_for_label_subset P l hCap hf hg S
  refine ⟨a,?_⟩
  intro L hL ρ l' hDisc hFree Act B C γ hs hInt
  dsimp only
  intro v r hr hOpp hSide
  let Γ' := BorderedWP.markedImage ρ
  let b := C.markedAxisEquiv.symm (B.curves.representative γ)
  let e := markedReferenceDeckEquiv ρ
  have hLast : (Fin.natAdd k (0 : Fin 1) : Fin (k+1)) = Fin.last k := by apply Fin.ext; simp
  have hLen : 0 < carrierBoundaryLengths k L (Fin.last k) := by
    rw [←hLast]
    simpa only [carrierBoundaryLengths,Fin.append_right] using hL 0
  obtain ⟨g,hWord,hCut,c,q,hq,hSeparates,hSplit⟩ := ha L hL ρ l'
  have hgs : InjOn (projection Γ' ∘ g.axis) (Ico 0 g.period) := hCut.1 0
  have hCuffG := marked_reference_cut_avoids_positive_cuff ρ a g hWord (Fin.last k) hLen
  have hClass : B.curves.classOf (C.markedAxisEquiv b) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hPeriod := (C.marked_axis_class_length_trace B.curves b).1
  rw [hClass] at hPeriod
  have hbs : InjOn (projection Γ' ∘ b.axis) (Ico 0 b.period) := by
    have h := (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
    rw [show B.curves.length γ = b.period from hPeriod] at h
    intro x hx y hy hxy
    exact h hx hy (Subtype.ext hxy)
  have hCuffB : axisSet (e (P.generator (Fin.last k)) : PSL2) ⊆ cutOpen Γ' cut(b) :=
    (ρ.property.boundary_frontier _ hLen).trans (marked_frontier_in_singletonCutOpen C γ hInt)
  have hq' : q.val ∈ axisSet (e (P.generator (Fin.last k)) : PSL2) := hLast ▸ hq
  obtain ⟨d,hd⟩ := actual_marked_cut_word_orbit_of_eq_opposite_cusp_partition P l ρ hL M D
    g b hgs hbs hCuffG hCuffB q hq' r hr c v (Ne.symm hSeparates) hOpp
    (fun j => (hSplit j).symm.trans (hSide j))
  have hRef : pslConjugateOrInverse (d.val a.deck) (primitiveReferenceWord ρ C γ) := by
    simpa only [hWord,MulEquiv.symm_apply_apply,primitiveReferenceWord] using hd
  exact ⟨⟨d,hRef⟩,referenceCutCover_lift_actual_curve ρ C M Act γ a.deck d hRef⟩

end WP.V5.Local.BorderedSource
