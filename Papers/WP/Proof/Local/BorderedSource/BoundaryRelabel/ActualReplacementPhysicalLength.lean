import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementPhysicalWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementPhysicalFibre
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalOppositeSides

/-! The actual primitive alternate geodesic has the regular original
physical length fibre on opening a nonloop pants cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Statements
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
  (Ico 0 (Classes.length l.group (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
variable (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group) (ι : Fin k ↪ Fin r)

local notation "K" => orderedCut l.group (κ ∘ ι)
local notation "F" => orderedCut l.group κ
local notation "D₀" => cutData l.group κ hi hs hd hf β
local notation "vAt" j:max => (D₀).edgeVertex j
local notation "η" => componentEquiv l.group (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "W" e:max => componentImage l.group K ((η).symm
  (nativeOrderedParentLabel l.group κ hi hs hd hf β ι (vAt (e,0))))

theorem actual_ordered_replacement_physical_twist_length_fibre_regular
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (hPants : ∀ a : Fin (D₀).components, (D₀).genus a = 0 ∧ (D₀).boundaryCount a = 3)
    {g : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P₀ g) (i : Fin (pantsDimension g n))
    (hOld : Classes.trace l.group (κ e) = OrbitSurface.projection l.group '' range (D.axis i).axis)
    (hWall : axisLift l.group (κ e) 1 = axisWall (D.axis i))
    (rho : BorderedWP.MarkedRepresentation P₀ L)
    (tau : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (hTw : ∀ t, BorderedWP.PhysicalTwistRelation D i rho (tau t) t) :
    ∃ (a : PrimitiveAxis (DeckGroup l.group) univ) (d : ℝ → ℝ),
      (primitiveLoop l.group a).Simple ∧ (primitiveLoop l.group a).trace ⊆ W e ∧
      Classes.classOf l.group a ≠ κ e ∧
      (∀ t, HasDerivAt (fun u : ℝ =>
        physicalLength ((tau u).val.hom (l.equivalence ((deckEquiv l.group).symm a.deck)))) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  obtain ⟨a,Y,Z,b,U,V,ha,hInside,hClass,hWord,hU,hV,hUF,hVF,hUV,hYU,hZV,hYnc,hZnc⟩ :=
    actual_ordered_replacement_reduced_word_in_original_chambers l.group κ hi hs hd hf β ι e hOmit hNe hPants
  have hFactorSides := fine_native_opposite_stabilizers_mem_physical_sides R.val l (D.axis i) (D.sides i)
    F (κ e) (orderedCutEquiv l.group κ hi e).property hOld hWall (orderedCut_simple l.group κ hs)
    (orderedCut_disjoint l.group κ hd) U V hU hV hUF hVF hUV Y Z hYU hZV
  let old := Classes.representative l.group (κ e)
  have hOldRange : range old.axis = axisWall (D.axis i) := by
    rw [← hWall,axisLift]
    simp [old]
  have hFibre (y z c : l.group)
      (hW : y*z = c*((deckEquiv l.group).symm a.deck)⁻¹*c⁻¹)
      (hy : l.equivalence y ∈ componentStabilizer (D.axis i) (D.sides i).left)
      (hz : l.equivalence z ∈ componentStabilizer (D.axis i) (D.sides i).right)
      (hyn : y ∉ Subgroup.zpowers ((deckEquiv l.group).symm old.deck))
      (hzn : z ∉ Subgroup.zpowers ((deckEquiv l.group).symm old.deck)) :
      ∃ d : ℝ → ℝ,
        (∀ t, HasDerivAt (fun u : ℝ =>
          physicalLength ((tau u).val.hom (l.equivalence ((deckEquiv l.group).symm a.deck)))) (d t) t) ∧
        Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton :=
    actual_replacement_physical_twist_length_fibre_regular l D i old a hOldRange
      y z c hW hy hz hyn hzn rho tau hTw
  rcases hFactorSides with ⟨hYL,hZR⟩ | ⟨hYR,hZL⟩
  · obtain ⟨d,hd',hc,hCrit⟩ := hFibre Y Z b hWord hYL hZR hYnc hZnc
    exact ⟨a,d,ha,hInside,hClass,hd',hc,hCrit⟩
  · have hWord' : Z*Y = (Z*b)*((deckEquiv l.group).symm a.deck)⁻¹*(Z*b)⁻¹ := by
      calc
        Z*Y = Z*(Y*Z)*Z⁻¹ := by group
        _ = _ := by rw [hWord]; group
    obtain ⟨d,hd',hc,hCrit⟩ := hFibre Z Y (Z*b) hWord' hZL hYR hZnc hYnc
    exact ⟨a,d,ha,hInside,hClass,hd',hc,hCrit⟩

#print axioms actual_ordered_replacement_physical_twist_length_fibre_regular

end WP.V5.BoundaryRelabelProposal
