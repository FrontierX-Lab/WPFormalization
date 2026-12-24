import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift
import Papers.WP.Proof.Local.CoreMarking.Marking
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

/-! Transport the original deck labels along a genuine quotient marking.
The homeomorphism and the homotopies of its physical meridians are input
to this covering-space step. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.SubgroupLoops (projectedLoop)
open WP.External.ShortLoopStraighteningGeometry

private def originalDeckPath (G : Subgroup SL(2, ℝ)) (a : G) :
    Path UpperHalfPlane.I (a • UpperHalfPlane.I) :=
  PathConnectedSpace.somePath _ _

/-- A closed loop with the literal original lifted deck endpoint. -/
def originalDeckLoop (G : Subgroup SL(2, ℝ)) (a : G) :
    ClosedLoop (OrbitSurface G) :=
  let p := originalDeckPath G a
  projectedLoop G p.toContinuousMap a (by
    change p 1 = a • p 0
    rw [p.target,p.source])

/-- Map every parameter of the same original closed loop through a quotient homeomorphism. -/
def quotientMarkedLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (p : ClosedLoop X) : ClosedLoop Y where
  map := (⟨h,h.continuous⟩ : C(X,Y)).comp p.map
  closed := congrArg h p.closed

/-- Lifted endpoints retain their real conjugacy classes when the quotient
homeomorphism carries the genuine closed meridians up to free homotopy. -/
theorem original_deck_conjugacy_of_quotient_meridian_transport
    (G K : Subgroup SL(2, ℝ)) [DiscreteTopology K] [IsCancelSMul K ℍ]
    (h : OrbitSurface G ≃ₜ OrbitSurface K) (F : ℍ ≃ₜ ℍ) (A : G ≃* K)
    (hF : ∀ z, OrbitSurface.projection K (F z) = h (OrbitSurface.projection G z))
    (hA : ∀ (a : G) z, F (a • z) = A a • F z)
    (a : G) (b : K)
    (hLoop : (quotientMarkedLoop h (originalDeckLoop G a)).UnorientedFreelyHomotopic
      (originalDeckLoop K b)) :
    ∃ t : K, b = t * A a * t⁻¹ ∨ b = t * (A a)⁻¹ * t⁻¹ := by
  let p := originalDeckPath G a
  let q := originalDeckPath K b
  let m : C(unitInterval,ℍ) := (⟨F,F.continuous⟩ : C(ℍ,ℍ)).comp p.toContinuousMap
  have hMap : OrbitSurface.projection K ∘ m = (quotientMarkedLoop h (originalDeckLoop G a)).map := by
    funext t
    exact hF (p t)
  have hEndpoint : m 1 = (A a : SL(2, ℝ)) • m 0 := by
    change F (p 1) = A a • F (p 0)
    rw [p.target,p.source]
    exact hA a _
  exact conjugateOrInverse_of_unorientedFreelyHomotopic K _ _ hLoop m
    q.toContinuousMap hMap rfl (A a) b hEndpoint
    (by
      change q 1 = b • q 0
      rw [q.target,q.source])

/-- A homeomorphism between the original two quotients that agrees on
one common local chart and carries the prescribed meridians yields all
fields of the original core marking. -/
theorem actual_core_marking_of_quotient_meridian_transport
    (R : CofiniteSurfaceGroup) (T : SurfaceGroup)
    (l : SL2Lift (Deck R.val)) (m : SL2Lift (Deck T))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    {a k : ℕ} (P : PeripheralSystem R.val (a+k)) (Q : PeripheralSystem T a) (B : BoundarySystem T k)
    (h : OrbitSurface l.group ≃ₜ OrbitSurface m.group) (x : ℍ)
    (hx : ∀ᶠ z in 𝓝 x,
      OrbitSurface.projection m.group z = h (OrbitSurface.projection l.group z))
    (hCusp : ∀ i : Fin a, (quotientMarkedLoop h
      (originalDeckLoop l.group (l.equivalence.symm (P.generator (Fin.castAdd k i))))).UnorientedFreelyHomotopic
      (originalDeckLoop m.group (m.equivalence.symm (Q.generator i))))
    (hBoundary : ∀ i : Fin k, (quotientMarkedLoop h
      (originalDeckLoop l.group (l.equivalence.symm (P.generator (Fin.natAdd a i))))).UnorientedFreelyHomotopic
      (originalDeckLoop m.group (m.equivalence.symm (B.axis i).deck))) :
    Nonempty (CoreMarking R T P Q B) := by
  obtain ⟨F,A,_,hNear,hF,hA⟩ :=
    original_SL_quotients_homeomorph_lift_of_common_local_id l.group m.group h x hx
  let e := l.equivalence.symm.trans (A.trans m.equivalence)
  have hLabel (a₀ : Deck R.val) (b₀ : Deck T)
      (hLoop : (quotientMarkedLoop h
        (originalDeckLoop l.group (l.equivalence.symm a₀))).UnorientedFreelyHomotopic
        (originalDeckLoop m.group (m.equivalence.symm b₀))) : pslConjugateOrInverse (e a₀) b₀ := by
    obtain ⟨t,ht | ht⟩ := original_deck_conjugacy_of_quotient_meridian_transport l.group m.group
      h F A hF hA (l.equivalence.symm a₀) (m.equivalence.symm b₀) hLoop
    · exact ⟨m.equivalence t,Or.inl (by
        simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply,e,MulEquiv.trans_apply]
          using congrArg m.equivalence ht)⟩
    · exact ⟨m.equivalence t,Or.inr (by
        simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply,e,MulEquiv.trans_apply]
          using congrArg m.equivalence ht)⟩
  refine ⟨{
    equivalence := e
    plane := F
    oriented := WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq F x hNear
    equivariant := ?_
    cusp_labels := fun i => hLabel _ _ (hCusp i)
    boundary_labels := fun i => hLabel _ _ (hBoundary i) }⟩
  intro a₀ z
  let d := l.equivalence.symm a₀
  have hInput : (a₀ : PSL2) • z = (d : SL(2,ℝ)) • z := by
    simpa only [d,MulEquiv.apply_symm_apply] using
      WP.V5.Task2.CriticalMoving.Joint.lift_action R.val l d z
  change F ((a₀ : PSL2) • z) = (m.equivalence (A d) : PSL2) • F z
  rw [hInput,WP.V5.Task2.CriticalMoving.Joint.lift_action T m]
  exact hA d z

end WP.V5.Local.MarkedReference
