import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeStableBoundaryRelabel
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp

/-! The original zero-slice measure is invariant under the actual individually
labelled cusp permutation, with its concrete marked relabelling retained. -/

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
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift WP.V5.ReindexedCut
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
local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D
local notation "V" l:max => Fin (native l D₀).components
local notation "F" => (J.typeSource g n st).family
local notation "L₀" => (fun _ : Fin n => (0 : ℝ))
local notation "zeroChart" => ((F).coordinates L₀ (fun _ => le_rfl))


private theorem relabel_plane_isotopy_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) : IsotopicToIdentity (f.trans g) := by
  obtain ⟨Fi,hF₀,hF₁,hF,hFi⟩ := hf
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := hg
  refine ⟨fun t => (Fi t).trans (G t),?_,?_,hG.comp (continuous_fst.prodMk hF),
    hFi.comp (continuous_fst.prodMk hGi)⟩
  · change (Fi ⟨0,by norm_num⟩).trans (G ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀,hG₀]
    rfl
  · change (Fi ⟨1,by norm_num⟩).trans (G ⟨1,by norm_num⟩) = f.trans g
    rw [hF₁,hG₁]

private def identityPeripheralRelabel {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : PeripheralRelabelling P 1 where
  deck := MulEquiv.refl _
  peripheral i := pslConjugateOrInverse_equivalence.refl (P.generator i)
  lift := Homeomorph.refl ℍ
  lift_isotopy := isotopicToIdentity_refl
  lift_equivariant _ _ := rfl

private def composePeripheralRelabel {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {σ τ : Equiv.Perm (Fin n)}
    (a : PeripheralRelabelling P σ) (b : PeripheralRelabelling P τ) :
    PeripheralRelabelling P (σ * τ) where
  deck := b.deck.trans a.deck
  peripheral i := pslConjugate_trans (a.peripheral (τ i))
    (pslConjugateOrInverse_map a.deck (b.peripheral i))
  lift := b.lift.trans a.lift
  lift_isotopy := relabel_plane_isotopy_trans b.lift_isotopy a.lift_isotopy
  lift_equivariant d z := by
    change a.lift (b.lift ((d : PSL2) • z)) = (a.deck (b.deck d) : PSL2) • a.lift (b.lift z)
    rw [b.lift_equivariant,a.lift_equivariant]

/-- The measured native permutation retains its actual action on each
individual cusp label on the original zero slice. -/
theorem exists_original_zero_peripheral_relabel_measure_preserving
    (l : SL2Lift (Deck (W.typeData g n st).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hStep : ∀ (D : ReferencePants AmbientRef AmbientPeripheral g) (u : Fin (native l D).components ≃ (V l))
      (s : Fin r → Bool) (b : Incidence n r (V l)),
      cuspSlide (reorientPantsIncidence (u ∘ multicurveIncidence (native l D)) s) b →
      ∃ (E : ReferencePants AmbientRef AmbientPeripheral g) (v : Fin (native l E).components ≃ (V l))
        (t : Fin r → Bool),
        reorientPantsIncidence (v ∘ multicurveIncidence (native l E)) t = b ∧
        ∀ (L : Fin n → ℝ) (C₀ : MeasurablePhysicalFNCoordinates D L),
          ∃ C₁ : MeasurablePhysicalFNCoordinates E L, C₀.measure = C₁.measure) :
    ∀ σ : Equiv.Perm (Fin n), ∃ R : PeripheralRelabelling AmbientPeripheral σ,
      MeasurePreserving (R.markedHomeomorph AmbientPeripheral L₀)
        (BorderedWP.markedFNMeasure zeroChart) (BorderedWP.markedFNMeasure zeroChart) := by
  classical
  intro σ
  by_cases hZero : r = 0
  · obtain ⟨R⟩ := nonempty_peripheralRelabelling AmbientPeripheral σ
    refine ⟨R,?_⟩
    exact original_measurable_marked_measure_preserved_of_common_cuff_traces l
      (MeasurablePhysicalFNCoordinates.ofClassical zeroChart) (MeasurablePhysicalFNCoordinates.ofClassical zeroChart)
      R (Equiv.refl _) (fun i => (Fin.cast hZero i).elim0)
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
  have hSwap (i j : Fin n) (hij : i ≠ j) : ∃ R : PeripheralRelabelling AmbientPeripheral (Equiv.swap i j),
      MeasurePreserving (R.markedHomeomorph AmbientPeripheral L₀)
        (BorderedWP.markedFNMeasure zeroChart) (BorderedWP.markedFNMeasure zeroChart) := by
    let L := L₀
    let hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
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
    obtain ⟨R,hR⟩ := original_same_chamber_cusp_swap_fixes_reference_cuffs AmbientPeripheral l D i j hij k hCusp
    have hm := original_measurable_marked_measure_preserved_of_common_cuff_traces l C₀ C₁ R (Equiv.refl _) hR
    rw [hC₀,hC₁] at hm
    exact ⟨R,hm⟩
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    let R := identityPeripheralRelabel AmbientPeripheral
    refine ⟨R,?_⟩
    have h : (R.markedHomeomorph AmbientPeripheral L₀ : _ → _) = id := by
      funext x
      refine Quot.inductionOn x fun ρ => ?_
      rfl
    rw [h]
    exact MeasurePreserving.id _
  | mul_swap f i j hij ih =>
    obtain ⟨R,hR⟩ := ih
    obtain ⟨T,hT⟩ := hSwap i j hij
    let Q := composePeripheralRelabel AmbientPeripheral R T
    refine ⟨Q,?_⟩
    have h : (Q.markedHomeomorph AmbientPeripheral L₀ : _ → _) =
        T.markedHomeomorph AmbientPeripheral L₀ ∘ R.markedHomeomorph AmbientPeripheral L₀ := by
      funext x
      refine Quot.inductionOn x fun ρ => ?_
      rfl
    rw [h]
    exact hT.comp hR

/-- This is the actual labelled action of the original measured zero-slice
permutation, with the path of native cusp moves constructed explicitly. -/
theorem original_zero_peripheral_relabel_measure_preserving
    (σ : Equiv.Perm (Fin n)) :
    ∃ R : PeripheralRelabelling AmbientPeripheral σ,
      MeasurePreserving (R.markedHomeomorph AmbientPeripheral L₀)
        (BorderedWP.markedFNMeasure zeroChart) (BorderedWP.markedFNMeasure zeroChart) := by
  obtain ⟨m,hm⟩ := WP.V5.Stage1.CoherentLift.Classical.exists_real_lifting_hom
    (Deck (AmbientRef).val) (AmbientRef).val.property.2
  let l := liftFromHom (Deck (AmbientRef).val) m hm
  let : IsCancelSMul (Deck (AmbientRef).val) ℍ :=
    native_free_of_torsionFree (Deck (AmbientRef).val) (AmbientRef).val.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck (AmbientRef).val) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck (AmbientRef).val) l
  exact exists_original_zero_peripheral_relabel_measure_preserving W J st l
    (original_native_measured_cusp_slide_with_frames W J st l) σ

end WP.V5.BoundaryRelabelProposal
