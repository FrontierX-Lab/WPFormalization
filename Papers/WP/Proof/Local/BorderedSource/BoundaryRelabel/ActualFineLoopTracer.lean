import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineEdgeStableLetter
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStableLetterLengthProfile
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeChamberTranslate
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawSideCatalog
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! Every actual loop cuff of the original fine quotient has its fixed
one-crossing stable tracer on the original marked representation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Local.WordMinimum WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut ConvexDomain
open WP.Geometry.HyperbolicCusps

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Γ" => R.val
local notation "Α" => E.axis
local notation "Δ" => l.group
local notation "C" => actualReferencePantsCut R l P E
local notation "κ" => (C).classes
local notation "F" => orderedCut Δ κ
local notation "β" => peripheralCuspClassEquiv Γ l P

set_option maxHeartbeats 1800000 in
-- Relating the two cut vertex types repeatedly unfolds the same coherent lift.
/-- The two actual fine lifts of a self-paired cuff give the original
stable letter, which is fixed in advance for every marked twist fibre. -/
theorem original_native_fine_loop_edge_has_stable_length_tracer
    (i : Fin (pantsDimension g n)) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hLoop : let T := cutData Δ κ (C).injective (C).simple (C).disjoint hf β
      T.edgeVertex (i, 0) = T.edgeVertex (i, 1)) :
    ∃ S : NonseparatingSides (E.sides i),
      (∀ (j : Fin (pantsDimension g n)), i ≠ j → ∀ {L : Fin n → ℝ}
        (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation E j rho tau t →
        physicalLength (tau.val.hom S.stableLetter) = physicalLength (rho.val.hom S.stableLetter)) ∧
      (∀ {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P L)
        (tau : ℝ → BorderedWP.MarkedRepresentation P L),
        (∀ t, BorderedWP.PhysicalTwistRelation E i rho (tau t) t) →
        ∃ a₀ a₁ : ℝ,
          (∀ t, 2 < |a₀*Real.exp (t/2)+a₁*Real.exp (-(t/2))|) ∧
          ∀ t, physicalLength ((tau t).val.hom S.stableLetter) =
            2*Real.arcosh (|a₀*Real.exp (t/2)+a₁*Real.exp (-(t/2))|/2)) := by
  classical
  let W := originalLiftedWall Γ Α i 1
  have hS : IsSimpleCut Γ Α := ⟨E.simple,E.disjoint⟩
  obtain ⟨x,y,hxy,_,_,hx,hy,_⟩ := wall_two_chambers Γ Α hS W
  let η := FiniteCut.MarkedCut.componentEquiv Δ κ (C).injective (C).simple (C).disjoint hf β
  let sv : Fin 2 → GlobalFactory.Components Δ F :=
    fun j => sideVertex Δ κ (C).injective (C).simple (C).disjoint (i,j)
  have hEq : sv 0 = sv 1 := by
    apply η.injective
    exact hLoop
  have hCommon (j : Fin 2) : sv j = sv 0 := by
    fin_cases j
    · rfl
    · exact hEq.symm
  have hTuple : prescribedNativeTuple Γ l Α = κ := by
    funext j
    exact ((C).class_eq j).symm
  let a := Classes.representative Δ (κ i)
  let b := nativePrimitiveAxis Γ l (Α i)
  have hClass : Classes.classOf Δ a = Classes.classOf Δ b := by
    change Classes.classOf Δ (Classes.representative Δ (κ i)) = _
    rw [Classes.class_representative,(C).class_eq]
    rfl
  obtain ⟨d,hd⟩ := native_same_class_axis_translate Δ a b hClass
  have hWall : axisLift Δ (κ i) d = W.val := by
    change axisLift Δ (κ i) d = (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (Α i).axis
    simp only [Subgroup.coe_one,one_smul,image_id']
    exact hd
  let F' := orderedCut Δ (prescribedNativeTuple Γ l Α)
  let hF : F = F' := congrArg (orderedCut Δ) hTuple.symm
  let e₀ : GlobalFactory.Components Δ F → GlobalFactory.Components Δ F' :=
    cast (congrArg (GlobalFactory.Components Δ) hF)
  let e := originalNativeCutDownstairsVertexEquiv Γ l Α
  have hCast (U V : Finset (Classes.Primitive Δ)) (h : U = V) (z : ℍ)
      (hzU : z ∈ FiniteCut.cutOpen Δ U) (hzV : z ∈ FiniteCut.cutOpen Δ V) :
      cast (congrArg (GlobalFactory.Components Δ) h) (factoryVertex Δ U z hzU) =
        factoryVertex Δ V z hzV := by
    subst V
    rfl
  have hRead (w : Vertex Γ Α) (hW : W.val ⊆ frontier (componentRegion Γ Α w)) :
      downstairsComponent Γ Α w = e (e₀ (sv 0)) := by
    obtain ⟨z,hz⟩ := componentRegion_nonempty Γ Α w
    have hOpen := prescribedNativeTuple_cutOpen Γ l Α
    have hz' : z ∈ FiniteCut.cutOpen Δ F := hTuple ▸ (hOpen.symm ▸ hz.1)
    have hCh := prescribedNativeTuple_chamber_eq Γ l Α w hz
    rw [hTuple] at hCh
    have hFr : frontier (pieceDomain Δ F z) = frontier (componentRegion Γ Α w) := by
      rw [frontier,frontier,(pieceDomain_closed Δ F z).closure_eq,
        pieceDomain_interior_eq_component Δ F z hz',(componentRegion_isOpen Γ Α w).interior_eq,
        pieceDomain,hCh]
    have hInc : axisLift Δ (κ i) d ⊆ frontier (pieceDomain Δ F z) := by
      rw [hFr,hWall]
      exact hW
    have hn := original_sideVertex_of_lift Δ κ (C).injective (C).simple (C).disjoint i d z hz' hInc
    have hs : factoryVertex Δ F z hz' = sv 0 := hn.symm.trans (hCommon _)
    have hFactory := originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l Α w z hz
    change e (factoryVertex Δ F' z (hOpen.symm ▸ hz.1)) =
      downstairsComponent Γ Α w at hFactory
    rw [←hFactory,←hCast F F' hF z hz' (hOpen.symm ▸ hz.1)]
    exact congrArg (e ∘ e₀) hs
  have hBelow : downstairsComponent Γ Α x = downstairsComponent Γ Α y :=
    (hRead x hx).trans (hRead y hy).symm
  obtain ⟨S,hSpec⟩ := original_fine_loop_edge_has_stable_length_tracer E i hxy hx hy hBelow
  exact ⟨S,hSpec,fun rho tau hTw =>
    original_stable_letter_length_exponential_profile E i S rho tau hTw⟩

end WP.V5.BoundaryRelabelProposal
