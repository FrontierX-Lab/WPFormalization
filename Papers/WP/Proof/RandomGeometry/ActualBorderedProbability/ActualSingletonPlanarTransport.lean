import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSingletonPlanarLabels
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceTupleOrbit

/-! Original marked transport preserves the exact planar side and each cusp
label of a literal singleton cut. The descriptor depends only on the
primitive unoriented reference class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.CoreEndsDictionary WP.V5.Local.CoreSL WP.V5.Spectral
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable {R T : CofiniteSurfaceGroup} {n : ℕ}
  (P : PeripheralSystem R.val n) (Q : PeripheralSystem T.val n)
  (l : SL2Lift (Deck R.val)) (k : SL2Lift (Deck T.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

/-- The actual geometric marking and its exact labelled peripheral words
transport the original physical one-waist descriptor and every planar label. -/
theorem original_singleton_planarSide_transport
    (a : PSLAxis R.val) (b : PSLAxis T.val)
    (ha : IsSimpleCut R.val (fun _ : Fin 1 => a))
    (hb : IsSimpleCut T.val (fun _ : Fin 1 => b))
    (f : Deck R.val ≃* Deck T.val) (hWord : b.deck = f a.deck)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (d : Deck R.val) (x : ℍ), F ((d : PSL2) • x) = (f d : PSL2) • F x)
    (hCusps : ∀ j, ∃ d : Deck T.val, f (P.generator j) = d * Q.generator j * d⁻¹)
    (S : Finset (Fin n)) :
    (originalSingletonCutData P l a ha).PlanarSide 0 S ↔
      (originalSingletonCutData Q k b hb).PlanarSide 0 S := by
  have hLabel (j : Fin n) : ∃ (p : primitiveParabolics l.group)
      (q : primitiveParabolics k.group) (d : Deck T.val),
      peripheralCuspClassEquiv R.val l P j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
      peripheralCuspClassEquiv T.val k Q j = Quotient.mk (parabolicCuspSetoid k.group) q ∧
      IsParabolicPSL (l.equivalence p.val : PSL2) ∧
      f (l.equivalence p.val) = d * k.equivalence q.val * d⁻¹ := by
    obtain ⟨d,hd⟩ := hCusps j
    have hP : l.equivalence (ActualCuspCountProof.peripheralLift R.val l P j) = P.generator j :=
      peripheralLift_project R.val l P j
    have hQ : k.equivalence (ActualCuspCountProof.peripheralLift T.val k Q j) = Q.generator j :=
      peripheralLift_project T.val k Q j
    refine ⟨ActualCuspCountProof.peripheralPrimitive R.val l P j,
      ActualCuspCountProof.peripheralPrimitive T.val k Q j,d,rfl,rfl,?_,?_⟩
    · change IsParabolicPSL (l.equivalence (ActualCuspCountProof.peripheralLift R.val l P j) : PSL2)
      rw [hP]
      exact P.parabolic j
    · change f (l.equivalence (ActualCuspCountProof.peripheralLift R.val l P j)) =
        d * k.equivalence (ActualCuspCountProof.peripheralLift T.val k Q j) * d⁻¹
      rw [hP,hQ]
      exact hd
  obtain ⟨I⟩ := nonempty_original_native_cut_isomorphism_of_marking R.val T.val
    (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ha hb l k (actual_reference_native_finite_area R l)
    (actual_reference_native_finite_area T k) (peripheralCuspClassEquiv R.val l P)
    (peripheralCuspClassEquiv T.val k Q) f (fun _ => hWord) R.property.2 F hF hAct hLabel
  exact I.planarSide 0 S

private theorem original_ordered_cutData_eq_of_tuple_eq
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (κ η : Fin 1 → Classes.Primitive Δ) (hi : Injective κ) (hi' : Injective η)
    (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
      (Ico 0 (Classes.length Δ (κ e))))
    (hs' : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (η e)).axis)
      (Ico 0 (Classes.length Δ (η e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (η i)) (Classes.trace Δ (η j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (h : κ = η) : cutData Δ κ hi hs hd hf β = cutData Δ η hi' hs' hd' hf β := by
  subst η
  rfl

/-- Basepoint changes and orientation reversal on a primitive word leave
its original native singleton cut descriptor identical. -/
theorem originalSingletonCutData_eq_of_referenceWordClass
    (a b : PSLAxis R.val) (ha : IsSimpleCut R.val (fun _ : Fin 1 => a))
    (hb : IsSimpleCut R.val (fun _ : Fin 1 => b))
    (hClass : referenceWordClass a.deck = referenceWordClass b.deck) :
    originalSingletonCutData P l a ha = originalSingletonCutData P l b hb := by
  unfold originalSingletonCutData
  dsimp only
  apply original_ordered_cutData_eq_of_tuple_eq
  funext i
  change Classes.classOf l.group (axisToNative R.val l a) =
    Classes.classOf l.group (axisToNative R.val l b)
  apply (Classes.class_eq_iff _ _ _).mpr
  let f := (axisDeckEquiv R.val l).symm
  obtain ⟨d,hd | hd⟩ := (referenceWordClass_eq_iff _ _).mp hClass
  · exact ⟨f d,Or.inl (by simpa only [axisToNative,f,map_mul,map_inv] using congrArg f hd)⟩
  · exact ⟨f d,Or.inr (by simpa only [axisToNative,f,map_mul,map_inv] using congrArg f hd)⟩

end WP.V5.GenuineChildCut
