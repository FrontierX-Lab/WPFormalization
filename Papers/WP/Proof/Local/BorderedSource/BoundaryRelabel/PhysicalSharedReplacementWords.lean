import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeChamberTranslate
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledSignedProducts

/-! The exact native period words and their lifted chambers give the
absolute reciprocal derivative in the actual PSL physical side groups. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Δ" => l.group
local notation "π" => OrbitSurface.projection l.group

/-- Two actual native side words at the same literal original cuff lift. -/
def nativeOpposingCuffWords (F : Finset (Classes.Primitive Δ))
    (c : Classes.Primitive Δ) (x y : Δ) : Prop :=
  ∃ u v : ℍ, u ∈ cutOpen Δ F ∧ v ∈ cutOpen Δ F ∧
    axisLift Δ c 1 ⊆ frontier (pieceDomain Δ F u) ∧
    axisLift Δ c 1 ⊆ frontier (pieceDomain Δ F v) ∧
    cutComponent Δ F u ≠ cutComponent Δ F v ∧
    x ∈ pieceStabilizer Δ F u ∧ y ∈ pieceStabilizer Δ F v

theorem actual_native_shared_period_words_physical_reciprocity
    {a b : PSLAxis R.val} (D : CutSides a) (E : CutSides b)
    (F K : Finset (Classes.Primitive Δ)) (c d : Classes.Primitive Δ)
    (hc : c ∈ F) (hd : d ∈ K)
    (hTraceA : Classes.trace Δ c = π '' range a.axis)
    (hTraceB : Classes.trace Δ d = π '' range b.axis)
    (hS : ∀ u ∈ F, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hT : ∀ u ∈ K, InjOn (π ∘ (Classes.representative Δ u).axis) (Ico 0 (Classes.length Δ u)))
    (hD : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (hE : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint (Classes.trace Δ u) (Classes.trace Δ v))
    (X Y Z γ : Δ)
    (hWallA : axisLift Δ c 1 = axisWall a) (hWallB : axisLift Δ d γ = axisWall b)
    (hXY : X*Y = ((deckEquiv Δ).symm (Classes.representative Δ c).deck)⁻¹)
    (hYZ : Y*Z = γ*((deckEquiv Δ).symm (Classes.representative Δ d).deck)⁻¹*γ⁻¹)
    (hA : nativeOpposingCuffWords l F c Y Z)
    (hB : nativeOpposingCuffWords l K d (γ⁻¹*X*γ) (γ⁻¹*Y*γ))
    (rho : Representation R) (tauA tauB : ℝ → Representation R)
    (P Q : SL(2, ℝ)) (hP : NormalizesImageAxis rho a.deck P) (hQ : NormalizesImageAxis rho b.deck Q)
    (hTwA : ∀ t : ℝ, ∃ B : SL(2, ℝ), SeparatingTwistRelation D rho (tauA t) B t)
    (hTwB : ∀ t : ℝ, ∃ B : SL(2, ℝ), SeparatingTwistRelation E rho (tauB t) B t) :
    ∃ k m : ℝ,
      HasDerivAt (fun t : ℝ => physicalLength ((tauA t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).hom a.deck)) m 0 ∧ |k| = |m| := by
  obtain ⟨u,v,hu,hv,huF,hvF,hUV,hY₀,hZ₀⟩ := hA
  obtain ⟨u',v',hu',hv',huF',hvF',hUV',hX₀,hY'₀⟩ := hB
  have hSidesA := fine_native_opposite_stabilizers_mem_physical_sides R.val l a D F c hc hTraceA
    hWallA hS hD u v hu hv huF hvF hUV Y Z hY₀ hZ₀
  obtain ⟨huT,hUF,hXT⟩ :=
    translated_native_chamber_frontier_and_stabilizer Δ K d γ (γ⁻¹*X*γ) u' hu' huF' hX₀
  obtain ⟨hvT,hVF,hYT⟩ :=
    translated_native_chamber_frontier_and_stabilizer Δ K d γ (γ⁻¹*Y*γ) v' hv' hvF' hY'₀
  have hX₁ : X ∈ pieceStabilizer Δ K (γ • u') := by
    rwa [show γ*(γ⁻¹*X*γ)*γ⁻¹ = X by group] at hXT
  have hY₁ : Y ∈ pieceStabilizer Δ K (γ • v') := by
    rwa [show γ*(γ⁻¹*Y*γ)*γ⁻¹ = Y by group] at hYT
  have hD' := different_native_chambers_remain_different_under_translation Δ K γ u' v' hu' hv' hUV'
  have hSidesB := fine_native_opposite_stabilizers_mem_physical_sides_at_lift R.val l b E K d hd hTraceB
    γ hWallB hT hE (γ • u') (γ • v') huT hvT hUF hVF hD' X Y hX₁ hY₁
  have hGenA := original_physical_wall_generator_of_native_axis R.val l a D
    (Classes.representative Δ c) (by rw [← hWallA]; simp [axisLift])
  have hGenB := original_physical_wall_generator_of_translated_native_axis R.val l b E
    (Classes.representative Δ d) γ hWallB
  have hSignedA : l.equivalence X*l.equivalence Y = a.deck ∨
      l.equivalence X*l.equivalence Y = a.deck⁻¹ := by
    rw [← map_mul,hXY,map_inv]
    rcases hGenA with hg | hg
    · exact Or.inr (congrArg Inv.inv hg)
    · exact Or.inl (by rw [hg,inv_inv])
  have hSignedB : l.equivalence Y*l.equivalence Z = b.deck ∨
      l.equivalence Y*l.equivalence Z = b.deck⁻¹ := by
    let g := (deckEquiv Δ).symm (Classes.representative Δ d).deck
    rw [← map_mul,hYZ,show γ*g⁻¹*γ⁻¹ = (γ*g*γ⁻¹)⁻¹ by group,map_inv]
    rcases hGenB with hg | hg
    · exact Or.inr (congrArg Inv.inv hg)
    · exact Or.inl (by rw [hg,inv_inv])
  apply actual_four_holed_signed_period_twist_length_absolute_reciprocity D E rho tauA tauB P Q
    hP hQ hTwA hTwB (l.equivalence X) (l.equivalence Y) (l.equivalence Z)
    hSignedA hSignedB hSidesA
  rcases hSidesB with ⟨hX,hY⟩ | ⟨hX,hY⟩
  · exact Or.inr ⟨hY,hX⟩
  · exact Or.inl ⟨hY,hX⟩

#print axioms actual_native_shared_period_words_physical_reciprocity

end WP.V5.BoundaryRelabelProposal
