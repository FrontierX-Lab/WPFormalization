import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourEndedSingletonCutDescriptor
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TransportedActualFNChart
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedRegluingAlongDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeTuple
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer

/-! Any two genuine simple waists in the original four-ended cofinite
reference are related by the native labelled two-pants geometry. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.OppositeRegluing
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

private theorem original_positive_cusp_signed_word
    (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {n : ℕ} (P : PeripheralSystem R.val n) (i : Fin n) :
    let b := peripheralCuspClassEquiv R.val l P i
    pslConjugateOrInverse (P.generator i) (l.equivalence (positiveCuspPrimitive l.group b)) := by
  intro b
  let G := cuspClassPrimitive l.group b
  let F := peripheralPrimitive R.val l P i
  have hClass : (Quotient.mk (parabolicCuspSetoid l.group) F : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) G := (Quotient.out_eq b).symm
  have hSigned : pslConjugateOrInverse (P.generator i) (l.equivalence G.val) := by
    obtain ⟨d,h | h⟩ := (parabolicCuspClass_eq_iff l.group F G).mp hClass
    · refine ⟨l.equivalence d, Or.inl ?_⟩
      have h' := congrArg l.equivalence h
      change l.equivalence G.val = l.equivalence (d * peripheralLift R.val l P i * d⁻¹) at h'
      simpa only [map_mul, map_inv, peripheralLift_project] using h'
    · refine ⟨l.equivalence d, Or.inr ?_⟩
      have h' := congrArg l.equivalence h
      change l.equivalence G.val = l.equivalence (d * (peripheralLift R.val l P i)⁻¹ * d⁻¹) at h'
      simpa only [map_mul, map_inv, peripheralLift_project] using h'
  apply pslConjugate_trans hSigned
  unfold positiveCuspPrimitive positiveParabolicGenerator
  change pslConjugateOrInverse (l.equivalence G.val)
    (l.equivalence (if 0 < cuspClassShift l.group b then G.val else G.val⁻¹))
  split_ifs
  · exact ⟨1,Or.inl (by simp)⟩
  · exact ⟨1,Or.inr (by simp)⟩

universe u v w
variable {Ψ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} Ψ}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {SB : SourceBundle A₀ hc}

/-- Relabel the fixed local four-ended reference so that the chosen
original marked waist goes to the other chosen actual primitive wall. -/
theorem original_four_ended_native_cuff_matching
    (W : ClassicalWPSource SB) (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 4)
    (D : ReferencePants R P 0) (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (r : PeripheralRelabelling P σ) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ r.deck a.deck = b.deck^s ∧
      r.lift '' axisWall a = axisWall b := by
  let A : Fin 1 → PSLAxis R.val := fun _ => a
  let B : Fin 1 → PSLAxis R.val := fun _ => b
  have hA : IsSimpleCut R.val A := ⟨fun _ => ha,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have hB : IsSimpleCut R.val B := ⟨fun _ => hb,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  let κ := prescribedNativeTuple R.val l A
  let η := prescribedNativeTuple R.val l B
  obtain ⟨hI,hS,hD⟩ := prescribedNativeTuple_simple_disjoint R.val l A hA
  obtain ⟨hJ,hT,hE⟩ := prescribedNativeTuple_simple_disjoint R.val l B hB
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  let X := cutData l.group κ hI hS hD hf β
  let Y := cutData l.group η hJ hT hE hf β
  have hGen := actual_reference_geometricGenus R l hf P D
  have hX : (∑ c : Fin X.components,X.genus c)+1+1 = 0+X.components := by
    have h := cut_euler l.group κ hI hS hD hf β
    change (∑ c : Fin X.components,X.genus c)+1+1 = CompleteFiniteType.geometricGenus l.group hf+X.components at h
    rwa [hGen] at h
  have hY : (∑ c : Fin Y.components,Y.genus c)+1+1 = 0+Y.components := by
    have h := cut_euler l.group η hJ hT hE hf β
    change (∑ c : Fin Y.components,Y.genus c)+1+1 = CompleteFiniteType.geometricGenus l.group hf+Y.components at h
    rwa [hGen] at h
  have hStX := native_marked_vertex_stable l.group κ hI hS hD hf β
  have hStY := native_marked_vertex_stable l.group η hJ hT hE hf β
  obtain ⟨u,hu,hgU,hcU⟩ := four_ended_singleton_cut_descriptor X (cut_connected l.group κ hI hS hD hf β) hX hStX
  obtain ⟨v,hv,hgV,hcV⟩ := four_ended_singleton_cut_descriptor Y (cut_connected l.group η hJ hT hE hf β) hY hStY
  obtain ⟨σ,hσ⟩ := four_ended_cusp_fibre_matching_permutation X Y u v hcU hcV
  let γ := σ.trans β
  let Y' := cutData l.group η hJ hT hE hf γ
  let χ : X.Isomorphism Y' := {
    vertexEquiv := u.symm.trans v
    flip := fun _ => false
    genus_eq := fun c => (hgV (v (u.symm c))).trans (hgU c).symm
    cusp_eq := hσ
    edge_eq := fun e j => by
      have h : e = 0 := Subsingleton.elim _ _
      subst e
      change v (u.symm (X.edgeVertex (0,j))) = Y.edgeVertex (0,j)
      rw [←hu j,u.symm_apply_apply,hv j] }
  obtain ⟨H,F,M,hF,hProj,hAct,hWaist,_,hCusps⟩ := exists_marked_original_regluing_with_positive_cusps
    l.group l.group κ hI hS hD hf β η hJ hT hE hf γ χ W hStX
  let f := l.equivalence.symm.trans (M.trans l.equivalence)
  have hFAct (d : Deck R.val) (z : ℍ) : F ((d : PSL2) • z) = (f d : PSL2) • F z := by
    let e := l.equivalence.symm d
    have he : l.equivalence e = d := l.equivalence.apply_symm_apply d
    change F ((d : PSL2) • z) = (l.equivalence (M e) : PSL2) • F z
    rw [←he,lift_action,lift_action]
    exact hAct e z
  have hPeripheral (i : Fin 4) : pslConjugateOrInverse (P.generator (σ i)) (f (P.generator i)) := by
    obtain ⟨c,hc⟩ := hCusps i
    have hp : pslConjugateOrInverse (l.equivalence (positiveCuspPrimitive l.group (β (σ i))))
        (f (l.equivalence (positiveCuspPrimitive l.group (β i)))) := by
      refine ⟨l.equivalence c,Or.inl ?_⟩
      simpa only [f, γ, Equiv.trans_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, map_mul, map_inv]
        using congrArg l.equivalence hc
    exact pslConjugate_trans (original_positive_cusp_signed_word R l P (σ i))
      (pslConjugate_trans hp (pslConjugateOrInverse_map f (pslConjugate_symm (original_positive_cusp_signed_word R l P i))))
  let r : PeripheralRelabelling P σ := ⟨f,hPeripheral,F,hF,hFAct⟩
  let π := OrbitSurface.projection l.group
  let q := liftHomeomorph R.val l
  have hκ : π '' range a.axis = Classes.trace l.group (κ 0) := by
    apply Set.image_injective.mpr q.injective
    rw [prescribedNativeTuple_trace R.val l A 0, image_image]
    rfl
  have hη : π '' range b.axis = Classes.trace l.group (η 0) := by
    apply Set.image_injective.mpr q.injective
    rw [prescribedNativeTuple_trace R.val l B 0, image_image]
    rfl
  let c : ℝ := (Classes.length l.group (κ 0))⁻¹ * Classes.length l.group (η 0)
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (Classes.length_pos l.group _).ne') (Classes.length_pos l.group _).ne'
  have hTrace : H '' Classes.trace l.group (κ 0) = Classes.trace l.group (η 0) := by
    ext x
    constructor
    · rintro ⟨p,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
      rw [hWaist 0 t]
      exact ⟨_,mem_range_self _,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      refine ⟨_,⟨_,mem_range_self (t/c),rfl⟩,?_⟩
      have h := hWaist 0 (t/c)
      change H (π ((Classes.representative l.group (κ 0)).axis (t/c))) =
        π ((Classes.representative l.group (η 0)).axis ((1 : ℤ) • (t/c)*c)) at h
      simpa only [one_zsmul,div_mul_cancel₀ _ hc] using h
  have hFull : (projection R.val ∘ r.lift) '' axisWall a = curveTrace b := by
    have he : (projection R.val ∘ r.lift) = q ∘ H ∘ π := by
      funext z
      exact congrArg q (hProj z)
    calc
      (projection R.val ∘ r.lift) '' axisWall a = (q ∘ H ∘ π) '' axisWall a := congrArg (fun g => g '' axisWall a) he
      _ = q '' (H '' (π '' range a.axis)) := by rw [image_image, image_image]; rfl
      _ = curveTrace b := by rw [hκ, hTrace, ←hη, image_image]; rfl
  obtain ⟨r',s,hs,hDeck,hWall,_⟩ := original_marked_comparison_rebase_at_cuff l a b ha hb r hFull
  exact ⟨σ,r',s,hs,hDeck,hWall⟩

#print axioms original_four_ended_native_cuff_matching

end WP.V5.BoundaryRelabelProposal
