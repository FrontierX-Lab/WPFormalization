import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport
import Papers.WP.Proof.Geometry.HyperbolicDisjointAxisClasses

/-! A complete ordered reference cut remains a disjoint simple ordered cut
under its actual geometric marking. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource WP.V5.Local.CutTree
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Topology.SimpleLoopPrimitive (mapLoop)

/-- All ordered reference axes remain literal primitive simple disjoint
geodesics in the same marked representation, with the original deck words. -/
theorem actual_marked_simple_cut_of_original_reference
    {R : CofiniteSurfaceGroup} {n r : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (l' : SL2Lift (Deck (BorderedWP.markedImage ρ))) [DiscreteTopology l'.group] [IsCancelSMul l'.group ℍ]
    (a : Fin r → PSLAxis R.val) (ha : IsSimpleCut R.val a) :
    ∃ b : Fin r → PSLAxis (BorderedWP.markedImage ρ), IsSimpleCut (BorderedWP.markedImage ρ) b ∧
      ∀ i, (b i).deck = markedReferenceDeckEquiv ρ (a i).deck := by
  let Γ := BorderedWP.markedImage ρ
  let e := markedReferenceDeckEquiv ρ
  obtain ⟨W, _, hW₀⟩ := ρ.property.marking
  have hW (d : Deck R.val) (z : ℍ) : W (d • z) = e d • W z := hW₀ d z
  let E := (markedOrbitHomeomorph e W hW).trans (liftHomeomorph Γ l').symm
  let F (i : Fin r) : C(unitInterval, ℍ) :=
    ⟨fun t => (a i).axis ((t : ℝ) * (a i).period),
      (a i).isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  have hFEnd (i : Fin r) : F i 1 = ((a i).deck : PSL2) • F i 0 := by
    change (a i).axis ((1 : ℝ) * (a i).period) = ((a i).deck : PSL2) • (a i).axis ((0 : ℝ) * (a i).period)
    simpa only [one_mul, zero_mul, zero_add] using ((a i).translates 0).symm
  let f (i : Fin r) : ClosedLoop (OrbitSurface R.val) :=
    { map := ⟨fun t => projection R.val (F i t), (continuous_projection R.val).comp (F i).continuous⟩
      closed := by
        change projection R.val (F i 0) = projection R.val (F i 1)
        exact (projection_eq_iff R.val _ _).mpr ⟨(a i).deck, (hFEnd i).symm⟩ }
  have hfSimple (i : Fin r) : (f i).Simple := by
    intro t ht u hu htu
    apply Subtype.ext
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    have hu₀ : 0 ≤ (u : ℝ) := u.property.1
    have ht₁ : (t : ℝ) < 1 := ht.2
    have hu₁ : (u : ℝ) < 1 := hu.2
    apply mul_right_cancel₀ (a i).period_pos.ne'
    exact ha.1 i ⟨mul_nonneg ht₀ (a i).period_pos.le, (by simpa using mul_lt_mul_of_pos_right ht₁ (a i).period_pos)⟩
      ⟨mul_nonneg hu₀ (a i).period_pos.le, (by simpa using mul_lt_mul_of_pos_right hu₁ (a i).period_pos)⟩ htu
  let f' (i : Fin r) := mapLoop
    (⟨E,E.continuous⟩ : C(OrbitSurface R.val,WP.Geometry.HyperbolicModel.OrbitSurface l'.group)) (f i)
  have hf'Simple (i : Fin r) : (f' i).Simple := by
    intro t ht u hu he
    exact hfSimple i ht hu (E.injective he)
  have hf'Disjoint (i j : Fin r) (hij : i ≠ j) : Disjoint (f' i).trace (f' j).trace := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ ⟨u, he⟩
    have hEq : (f j).map u = (f i).map t := E.injective he
    exact Set.disjoint_left.mp (ha.2 i j hij)
      (show (f i).map t ∈ pslAxisTrace R.val (a i) from ⟨F i t, ⟨(t : ℝ) * (a i).period, rfl⟩, rfl⟩)
      (hEq ▸ (show (f j).map u ∈ pslAxisTrace R.val (a j) from ⟨F j u, ⟨(u : ℝ) * (a j).period, rfl⟩, rfl⟩))
  let F' (i : Fin r) : C(unitInterval, ℍ) := ⟨W ∘ F i, W.continuous.comp (F i).continuous⟩
  let γ (i : Fin r) := l'.equivalence.symm (e (a i).deck)
  have hProj (i : Fin r) (t : unitInterval) :
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l'.group (F' i t) = (f' i).map t := by
    apply (liftHomeomorph Γ l').injective
    change projection Γ (W (F i t)) =
      liftHomeomorph Γ l' ((liftHomeomorph Γ l').symm (markedOrbitHomeomorph e W hW ((f i).map t)))
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hEnd (i : Fin r) : F' i 1 = (γ i : SL(2,ℝ)) • F' i 0 := by
    change W (F i 1) = (γ i : SL(2,ℝ)) • W (F i 0)
    rw [hFEnd]
    change W ((a i).deck • F i 0) = _
    rw [hW, ← lift_action Γ l', show l'.equivalence (γ i) = e (a i).deck from MulEquiv.apply_symm_apply _ _]
    rfl
  have hAx (i : Fin r) : 2 < |Matrix.trace (γ i : SL(2,ℝ)).val| :=
    (isAxial_mk_iff _).mp ((l'.projects (γ i)).symm ▸
      (show IsAxial (l'.equivalence (γ i) : PSL2) by
        simpa only [γ, MulEquiv.apply_symm_apply] using marked_reference_axis_is_axial ρ l (a i)))
  have hPrim (i : Fin r) := primitive_of_simple_hyperbolic_lift l'.group (f' i) (hf'Simple i)
    (F' i) (hProj i) (γ i) (hEnd i) (hAx i)
  let q (i : Fin r) := primitiveAxis l'.group (γ i) (hAx i) (hPrim i)
  let b (i : Fin r) : PSLAxis Γ := {
    deck := l'.equivalence (γ i)
    axis := (q i).axis
    isometry := (q i).isometry
    period := (q i).period
    period_pos := (q i).period_pos
    translates := fun t => (lift_action Γ l' (γ i) _).trans ((q i).translates t)
    primitive := fun d m hm he => hPrim i (l'.equivalence.symm d) m hm (by
      apply l'.equivalence.injective
      simpa only [map_pow,MulEquiv.apply_symm_apply] using he) }
  refine ⟨b, ⟨?_, ?_⟩, fun _ => MulEquiv.apply_symm_apply _ _⟩
  · intro i t ht u hu he
    exact simple_hyperbolicAxis_injOn l'.group (f' i) (hf'Simple i) (F' i) (hProj i)
      (γ i) (hEnd i) (hAx i) ht hu ((liftHomeomorph Γ l').injective he)
  · intro i j hij
    rcases canonical_classes_equal_or_disjoint l'.group (f' i) (f' j) (hf'Simple i) (hf'Simple j)
      (F' i) (F' j) (hProj i) (hProj j) (γ i) (γ j) (hEnd i) (hEnd j) (hAx i) (hAx j)
      (hPrim i) (hPrim j) (hf'Disjoint i j hij) with he | hd
    · obtain ⟨d, hd⟩ := (Classes.class_eq_iff l'.group (q i) (q j)).mp he
      let K := (deckEquiv l'.group).symm.trans (l'.equivalence.trans e.symm)
      have hK (v : Fin r) : K (q v).deck = (a v).deck := by
        change e.symm (l'.equivalence ((deckEquiv l'.group).symm (deckEquiv l'.group (γ v)))) = _
        simp only [γ, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
      have hSame : pslConjugateOrInverse (a i).deck (a j).deck := by
        rcases hd with hd | hd
        · exact ⟨K d, Or.inl (by simpa only [hK, map_mul, map_inv] using congrArg K hd)⟩
        · exact ⟨K d, Or.inr (by simpa only [hK, map_mul, map_inv] using congrArg K hd)⟩
      have hTrace := pslAxisTrace_eq_of_conjugateOrInverse (a i) (a j) hSame
      exact False.elim (Set.disjoint_left.mp (ha.2 i j hij)
        (show projection R.val ((a i).axis 0) ∈ pslAxisTrace R.val (a i) from ⟨_, ⟨0, rfl⟩, rfl⟩)
        (hTrace.symm ▸ (show projection R.val ((a i).axis 0) ∈ pslAxisTrace R.val (a i) from ⟨_, ⟨0, rfl⟩, rfl⟩)))
    · apply Set.disjoint_left.mpr
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨u, rfl⟩, he⟩
      have he' : liftHomeomorph Γ l' (WP.Geometry.HyperbolicModel.OrbitSurface.projection l'.group ((q j).axis u)) =
          liftHomeomorph Γ l' (WP.Geometry.HyperbolicModel.OrbitSurface.projection l'.group ((q i).axis t)) := he
      have hEq := (liftHomeomorph Γ l').injective he'
      exact Set.disjoint_left.mp hd ⟨_, ⟨t, rfl⟩, rfl⟩ (hEq ▸ ⟨_, ⟨u, rfl⟩, rfl⟩)

end WP.V5.GenuineChildCut
