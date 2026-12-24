import Papers.WP.Proof.Tight.JointCuspStraight

/-! Read a simple two-arc corner on the marked quotient before pulling its
exact closing deck element back to the reference surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspPair
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspStraight

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)

local notation "G" => markedImage ρ
local notation "π" => projection (G)

theorem pull (d : Deck R.val) (F : C(I, ℍ)) (ht : F 1 = ρ.val.hom d • F 0)
    (hi : InjOn ((π) ∘ F) (Ico (0 : I) 1)) : Embedded d := by
  obtain ⟨W, _, hW⟩ := ρ.property.marking
  let T : C(I, ℍ) := ⟨fun t => W.symm (F t), W.symm.continuous.comp F.continuous⟩
  have hT (t : I) : W (T t) = F t := W.apply_symm_apply _
  refine ⟨T, W.injective ?_, ?_⟩
  · rw [hT, hW, hT, ht]
  intro t ht s hs he
  obtain ⟨g, hg⟩ := (projection_eq_iff R.val (T t) (T s)).mp he
  apply hi ht hs
  apply (projection_eq_iff (G) (F t) (F s)).mpr
  refine ⟨markedReferenceDeckEquiv ρ g, ?_⟩
  change ρ.val.hom g • F t = F s
  change (g : PSL2) • T t = T s at hg
  rw [← hT t, ← hW, hg, hT]

def Join (x v y : ℍ) : Prop :=
  ∃ (U : Path x v) (V : Path v y), Injective ((π) ∘ U) ∧ Injective ((π) ∘ V) ∧
    ∀ z ∈ range ((π) ∘ U), z ∈ range ((π) ∘ V) → z = (π) x ∨ z = (π) v

theorem read (x v y : ℍ) (d : Deck R.val) (he : y = ρ.val.hom d • x)
    (hj : Join ρ x v y) : Embedded d := by
  obtain ⟨U, V, hU, hV, hm⟩ := hj
  let F : C(I, ℍ) := ⟨U.trans V, (U.trans V).continuous⟩
  apply pull ρ d F
  · change (U.trans V) 1 = ρ.val.hom d • (U.trans V) 0
    rw [(U.trans V).target, (U.trans V).source, he]
  have h : (π) y = (π) x :=
    ((projection_eq_iff (G) x y).mpr ⟨markedReferenceDeckEquiv ρ d, he.symm⟩).symm
  exact two_projected_arcs_comp_simple_loop (π) U V h hU hV hm

end WP.V5.GenuineChildCut.CuspPair
end
