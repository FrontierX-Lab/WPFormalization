import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalSharedReplacementWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCrossedLengthFibres

/-! The same native reduced arc words identify the original marked
measure at any actual common choice of lifted old and replacement cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Δ" => l.group
local notation "π" => OrbitSurface.projection Δ

private theorem translated_reduced_native_side_words
    (a : PSLAxis R.val) (D : CutSides a) (F : Finset (Classes.Primitive Δ)) (c : Classes.Primitive Δ)
    (hc : c ∈ F) (hTrace : Classes.trace Δ c = π '' range a.axis)
    (hS : ∀ u ∈ F, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hD : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (γ x y : Δ) (hWall : axisLift Δ c γ = axisWall a)
    (hOpp : nativeOpposingCuffWords l F c x y)
    (hx : x ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hy : y ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck)) :
    let x' := l.equivalence (γ*x*γ⁻¹)
    let y' := l.equivalence (γ*y*γ⁻¹)
    (((x' ∈ componentStabilizer a D.left ∧ y' ∈ componentStabilizer a D.right) ∨
      (x' ∈ componentStabilizer a D.right ∧ y' ∈ componentStabilizer a D.left))) ∧
      ¬ Commute a.deck x' ∧ ¬ Commute a.deck y' := by
  obtain ⟨u,v,hu,hv,huF,hvF,hUV,hX,hY⟩ := hOpp
  obtain ⟨huT,huFT,hXT⟩ := translated_native_chamber_frontier_and_stabilizer Δ F c γ x u hu huF hX
  obtain ⟨hvT,hvFT,hYT⟩ := translated_native_chamber_frontier_and_stabilizer Δ F c γ y v hv hvF hY
  have hDistinct := different_native_chambers_remain_different_under_translation Δ F γ u v hu hv hUV
  refine ⟨fine_native_opposite_stabilizers_mem_physical_sides_at_lift R.val l a D F c hc hTrace γ hWall
    hS hD (γ • u) (γ • v) huT hvT huFT hvFT hDistinct _ _ hXT hYT,?_,?_⟩
  · exact original_translated_physical_axis_not_commute_of_native_noncuff_power R.val l
      a D (Classes.representative Δ c) γ x hWall hx
  · exact original_translated_physical_axis_not_commute_of_native_noncuff_power R.val l
      a D (Classes.representative Δ c) γ y hWall hy

/-- The actual arc quartet gives both based physical period words and
their opposing native side memberships with the same upper-plane lift. -/
theorem original_translated_native_shared_period_words
    (a b : PSLAxis R.val) (U : CutSides a) (V : CutSides b)
    (F K : Finset (Classes.Primitive Δ)) (c d : Classes.Primitive Δ)
    (hc : c ∈ F) (hd : d ∈ K)
    (hTraceA : Classes.trace Δ c = π '' range a.axis)
    (hTraceB : Classes.trace Δ d = π '' range b.axis)
    (hS : ∀ u ∈ F, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hT : ∀ u ∈ K, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hD : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (hE : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (X Y Z γ δ : Δ)
    (hWallA : axisLift Δ c δ = axisWall a) (hWallB : axisLift Δ d (δ*γ) = axisWall b)
    (hXY : X*Y = ((deckEquiv Δ).symm (Classes.representative Δ c).deck)⁻¹)
    (hYZ : Y*Z = γ*((deckEquiv Δ).symm (Classes.representative Δ d).deck)⁻¹*γ⁻¹)
    (hA : nativeOpposingCuffWords l F c Y Z)
    (hB : nativeOpposingCuffWords l K d (γ⁻¹*X*γ) (γ⁻¹*Y*γ))
    (hYa : Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hZa : Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hXb : γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ d).deck))
    (hYb : γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ d).deck)) :
    let x := l.equivalence (δ*X*δ⁻¹)
    let y := l.equivalence (δ*Y*δ⁻¹)
    let z := l.equivalence (δ*Z*δ⁻¹)
    (x*y = a.deck ∨ x*y = a.deck⁻¹) ∧
    (y*z = b.deck ∨ y*z = b.deck⁻¹) ∧
    ((y ∈ componentStabilizer a U.left ∧ z ∈ componentStabilizer a U.right) ∨
      (y ∈ componentStabilizer a U.right ∧ z ∈ componentStabilizer a U.left)) ∧
    ((y ∈ componentStabilizer b V.left ∧ x ∈ componentStabilizer b V.right) ∨
      (y ∈ componentStabilizer b V.right ∧ x ∈ componentStabilizer b V.left)) ∧
    ¬ Commute a.deck y ∧ ¬ Commute a.deck z ∧ ¬ Commute b.deck x ∧ ¬ Commute b.deck y := by
  let x := l.equivalence (δ*X*δ⁻¹)
  let y := l.equivalence (δ*Y*δ⁻¹)
  let z := l.equivalence (δ*Z*δ⁻¹)
  have hSidesA := translated_reduced_native_side_words l a U F c hc hTraceA
    hS hD δ Y Z hWallA hA hYa hZa
  have hSidesB := translated_reduced_native_side_words l b V K d hd hTraceB hT hE
    (δ*γ) (γ⁻¹*X*γ) (γ⁻¹*Y*γ) hWallB hB hXb hYb
  dsimp only at hSidesA hSidesB
  rw [show (δ*γ)*(γ⁻¹*X*γ)*(δ*γ)⁻¹ = δ*X*δ⁻¹ by group,
    show (δ*γ)*(γ⁻¹*Y*γ)*(δ*γ)⁻¹ = δ*Y*δ⁻¹ by group] at hSidesB
  let gA := δ*((deckEquiv Δ).symm (Classes.representative Δ c).deck)*δ⁻¹
  let gB := (δ*γ)*((deckEquiv Δ).symm (Classes.representative Δ d).deck)*(δ*γ)⁻¹
  have hGa : l.equivalence gA = a.deck ∨ l.equivalence gA = a.deck⁻¹ :=
    original_physical_wall_generator_of_translated_native_axis R.val l a U
      (Classes.representative Δ c) δ hWallA
  have hGb : l.equivalence gB = b.deck ∨ l.equivalence gB = b.deck⁻¹ :=
    original_physical_wall_generator_of_translated_native_axis R.val l b V (Classes.representative Δ d) (δ*γ) hWallB
  have hXa : x*y = (l.equivalence gA)⁻¹ := by
    change l.equivalence (δ*X*δ⁻¹) * l.equivalence (δ*Y*δ⁻¹) = _
    rw [←map_mul,←map_inv]
    apply congrArg l.equivalence
    calc
      _ = δ*(X*Y)*δ⁻¹ := by group
      _ = _ := by rw [hXY]; dsimp [gA]; group
  have hYb' : y*z = (l.equivalence gB)⁻¹ := by
    change l.equivalence (δ*Y*δ⁻¹) * l.equivalence (δ*Z*δ⁻¹) = _
    rw [←map_mul,←map_inv]
    apply congrArg l.equivalence
    calc
      _ = δ*(Y*Z)*δ⁻¹ := by group
      _ = _ := by rw [hYZ]; dsimp [gB]; group
  have hSignedA : x*y = a.deck ∨ x*y = a.deck⁻¹ := by
    rcases hGa with h | h
    · exact Or.inr (by rwa [h] at hXa)
    · exact Or.inl (by rwa [h,inv_inv] at hXa)
  have hSignedB : y*z = b.deck ∨ y*z = b.deck⁻¹ := by
    rcases hGb with h | h
    · exact Or.inr (by rwa [h] at hYb')
    · exact Or.inl (by rwa [h,inv_inv] at hYb')
  have hSidesB' : (y ∈ componentStabilizer b V.left ∧ x ∈ componentStabilizer b V.right) ∨
      (y ∈ componentStabilizer b V.right ∧ x ∈ componentStabilizer b V.left) := by
    rcases hSidesB.1 with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  exact ⟨hSignedA,hSignedB,hSidesA.1,hSidesB',hSidesA.2.1,hSidesA.2.2,hSidesB.2.1,hSidesB.2.2⟩

/-- One genuine native change of cuff preserves the entire original marked
WP measure. The same actual arc quartet reads both changed periods,
and the marking matches the original common cuff traces. -/
theorem original_native_replacement_preserves_ambient_marked_measure
    {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D E : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i : Fin (pantsDimension g n))
    (hCommonTrace : ∀ j : Fin (pantsDimension g n), j ≠ i →
      (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis j))
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (E.axis i).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).right else (E.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).left else (E.sides i).right))
    (F K : Finset (Classes.Primitive Δ)) (c d : Classes.Primitive Δ)
    (hc : c ∈ F) (hd : d ∈ K)
    (hTraceA : Classes.trace Δ c = π '' range (D.axis i).axis)
    (hTraceB : Classes.trace Δ d = π '' range b.axis)
    (hS : ∀ u ∈ F, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hT : ∀ u ∈ K, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hD : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (hE : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (X Y Z γ δ : Δ)
    (hWallA : axisLift Δ c δ = axisWall (D.axis i)) (hWallB : axisLift Δ d (δ*γ) = axisWall b)
    (hXY : X*Y = ((deckEquiv Δ).symm (Classes.representative Δ c).deck)⁻¹)
    (hYZ : Y*Z = γ*((deckEquiv Δ).symm (Classes.representative Δ d).deck)⁻¹*γ⁻¹)
    (hA : nativeOpposingCuffWords l F c Y Z)
    (hB : nativeOpposingCuffWords l K d (γ⁻¹*X*γ) (γ⁻¹*Y*γ))
    (hYa : Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hZa : Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hXb : γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ d).deck))
    (hYb : γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ d).deck)) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  obtain ⟨hSignedA,hSignedB,hSidesA,hSidesB,hAy,hAz,hBx,hBy⟩ :=
    original_translated_native_shared_period_words l (D.axis i) b (D.sides i) V
      F K c d hc hd hTraceA hTraceB hS hT hD hE X Y Z γ δ hWallA hWallB hXY hYZ hA hB hYa hZa hXb hYb
  refine original_bordered_ambient_changed_cuff_measure_of_shared_period_words l D E C₀ C₁ r i
    ?_ ?_ b V s hs hAxis flip hLeft hRight _ _ _ hSignedA hSignedB hSidesA hSidesB hAy hAz hBx hBy
  · dsimp only
    intro p j
    exact (original_bordered_common_cuff_trace_chart_covariance
      l C₀ C₁ r j.val j.val (hCommonTrace j.val j.property)).1 p
  · dsimp only
    intro p j t
    exact (original_bordered_common_cuff_trace_chart_covariance
      l C₀ C₁ r j.val j.val (hCommonTrace j.val j.property)).2 p t

/-- The same native arc quartet supplies every physical side, signed
period, and noncommutation premise of the one-cuff marked measure law.
The common deck translation places it at the selected original waist. -/
theorem original_native_replacement_preserves_single_cuff_marked_measure
    {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D E : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i : Fin (pantsDimension g n))
    (hOne : Subsingleton (Fin (pantsDimension g n)))
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (E.axis i).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).right else (E.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (E.axis i)
        (if flip then (E.sides i).left else (E.sides i).right))
    (F K : Finset (Classes.Primitive Δ)) (c d : Classes.Primitive Δ)
    (hc : c ∈ F) (hd : d ∈ K)
    (hTraceA : Classes.trace Δ c = π '' range (D.axis i).axis)
    (hTraceB : Classes.trace Δ d = π '' range b.axis)
    (hS : ∀ u ∈ F, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hT : ∀ u ∈ K, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hD : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (hE : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (X Y Z γ δ : Δ)
    (hWallA : axisLift Δ c δ = axisWall (D.axis i)) (hWallB : axisLift Δ d (δ*γ) = axisWall b)
    (hXY : X*Y = ((deckEquiv Δ).symm (Classes.representative Δ c).deck)⁻¹)
    (hYZ : Y*Z = γ*((deckEquiv Δ).symm (Classes.representative Δ d).deck)⁻¹*γ⁻¹)
    (hA : nativeOpposingCuffWords l F c Y Z)
    (hB : nativeOpposingCuffWords l K d (γ⁻¹*X*γ) (γ⁻¹*Y*γ))
    (hYa : Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hZa : Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ c).deck))
    (hXb : γ⁻¹*X*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ d).deck))
    (hYb : γ⁻¹*Y*γ ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ d).deck)) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  refine original_native_replacement_preserves_ambient_marked_measure l D E C₀ C₁ r i
    ?_ b V s hs hAxis flip hLeft hRight F K c d hc hd hTraceA hTraceB hS hT hD hE X Y Z γ δ
    hWallA hWallB hXY hYZ hA hB hYa hZa hXb hYb
  intro j hj
  exact (hj (hOne.elim j i)).elim

#print axioms original_translated_native_shared_period_words
#print axioms original_native_replacement_preserves_ambient_marked_measure
#print axioms original_native_replacement_preserves_single_cuff_marked_measure

end WP.V5.BoundaryRelabelProposal
