import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeTuple
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog
import Papers.WP.Proof.Geometry.HyperbolicAxisDeformation

/-! The ordered native cut's chosen primitive lifts are genuine original
PSL axes with the same orientations, periods and marked physical frames. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers
open WP.V5.Task2.CriticalMoving.Joint (lift_action liftHomeomorph)
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain Axial Classification Deformation

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- Original PSL representative of the canonical primitive axis in the
literal native complete lifted quotient. -/
def nativeReferencePSLAxis (c : Classes.Primitive l.group) : PSLAxis Γ := by
  let a := Classes.representative l.group c
  let E := (deckEquiv l.group).symm.trans l.equivalence
  refine ⟨E a.deck,a.axis,a.isometry,a.period,a.period_pos,?_,?_⟩
  · intro t
    change (l.equivalence ((deckEquiv l.group).symm a.deck) : PSL2) • a.axis t = _
    rw [lift_action Γ l ((deckEquiv l.group).symm a.deck)]
    have ha := a.translates t
    rw [← (deckEquiv l.group).apply_symm_apply a.deck,deckEquiv_apply] at ha
    exact ha
  · intro d n hn he
    apply a.primitive (E.symm d) n hn
    simpa only [map_pow,E.symm_apply_apply] using congrArg E.symm he

omit [DiscreteTopology l.group] in
/-- The canonical PSL representatives still name exactly the original
native ordered tuple, without a change of any curve class. -/
theorem prescribedNativeTuple_nativeReferencePSLAxis {r : ℕ} (κ : Fin r → Classes.Primitive l.group) :
    prescribedNativeTuple Γ l (nativeReferencePSLAxis Γ l ∘ κ) = κ := by
  funext i
  let a := Classes.representative l.group (κ i)
  have hd : (nativePrimitiveAxis Γ l (nativeReferencePSLAxis Γ l (κ i))).deck = a.deck := by
    change (deckEquiv l.group) (l.equivalence.symm
      (l.equivalence ((deckEquiv l.group).symm a.deck))) = a.deck
    rw [l.equivalence.symm_apply_apply,(deckEquiv l.group).apply_symm_apply]
  change Classes.classOf l.group (nativePrimitiveAxis Γ l (nativeReferencePSLAxis Γ l (κ i))) = κ i
  calc
    _ = Classes.classOf l.group a := (Classes.class_eq_iff l.group _ _).mpr
      ⟨1,Or.inl (by simpa only [one_mul,inv_one,mul_one] using hd.symm)⟩
    _ = κ i := Classes.class_representative l.group (κ i)

omit [DiscreteTopology l.group] in
/-- The canonical PSL axes are exactly the original simple ordered cut. -/
theorem nativeReferencePSLAxes_simple {r : ℕ} (κ : Fin r → Classes.Primitive l.group)
    (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j))) :
    IsSimpleCut Γ (nativeReferencePSLAxis Γ l ∘ κ) := by
  let Q := liftHomeomorph Γ l
  constructor
  · intro i s hS t hT h
    exact hs i hS hT (Q.injective h)
  · intro i j hij
    have hTrace (k : Fin r) : pslAxisTrace Γ ((nativeReferencePSLAxis Γ l ∘ κ) k) =
        Q '' Classes.trace l.group (κ k) := by
      have h := prescribedNativeTuple_trace Γ l (nativeReferencePSLAxis Γ l ∘ κ) k
      rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ] at h
      exact h.symm
    rw [hTrace,hTrace]
    exact disjoint_image_of_injective Q.injective (hd i j hij)

omit [DiscreteTopology l.group] in
/-- The chosen native physical frame is an oriented PSL frame of the same
canonical primitive, with its exact native period on the entire plane. -/
theorem nativeReferencePSLAxis_lift_frame (c : Classes.Primitive l.group) (d : l.group) :
    (orderedLiftedWall Γ (fun _ : Fin 1 => nativeReferencePSLAxis Γ l c) 0 (l.equivalence d)).val =
        range (conjugateAxis (liftFrame l.group c d)) ∧
    ∀ z : ℍ, ((l.equivalence d * (nativeReferencePSLAxis Γ l c).deck * (l.equivalence d)⁻¹ : Deck Γ) : PSL2) •
      (liftFrame l.group c d • z) = liftFrame l.group c d • (diagonal (Classes.length l.group c) • z) := by
  let a := Classes.representative l.group c
  let γ := (deckEquiv l.group).symm a.deck
  let A : SL(2,ℝ) := γ.val
  have hAct (x : ℍ) : (l.equivalence γ : PSL2) • x = A • x := lift_action Γ l γ x
  have hD (x : ℍ) : (l.equivalence d : PSL2) • x = (d : SL(2,ℝ)) • x := lift_action Γ l d x
  constructor
  · change (fun x : ℍ => (l.equivalence d : PSL2) • x) '' range a.axis = _
    rw [show (fun x : ℍ => (l.equivalence d : PSL2) • x) = fun x : ℍ => (d : SL(2,ℝ)) • x from funext hD]
    exact axisLift_eq_normalized l.group c d
  · intro z
    have hγ := representedAxis_hyperbolic l.group a γ ((deckEquiv l.group).apply_symm_apply a.deck).symm
    have hFrame : liftFrame l.group c d = (d : SL(2,ℝ))*conjugator A hγ := rfl
    have hLen : Classes.length l.group c = traceLength A := by
      rw [← translationLength_eq_traceLength A hγ]
      have hh := a.translates
      change a.period = _
      apply Uniqueness.period_eq_translationLength A a.axis a.isometry a.period a.period_pos
      intro t
      have h := hh t
      rw [← (deckEquiv l.group).apply_symm_apply a.deck,deckEquiv_apply] at h
      exact h
    change (((l.equivalence d * l.equivalence γ * (l.equivalence d)⁻¹ : Deck Γ) : PSL2) • _) = _
    rw [hFrame,hLen]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul]
    have hDD (x : ℍ) : ((l.equivalence d : Deck Γ) : PSL2)⁻¹ • ((d : SL(2,ℝ)) • x) = x := by
      rw [← hD,inv_smul_smul]
    rw [hDD,hAct,Deformation.action_via_conjugator,hD]

end WP.V5.Local.CutTree
