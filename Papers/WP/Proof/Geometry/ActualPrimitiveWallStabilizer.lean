import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Period
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! A primitive hyperbolic wall has its literal cyclic stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

open WP.External.HyperbolicPacking
open Axial Axial.PrimitiveRoots

/-- An actual matrix deck element preserving a primitive hyperbolic axis
is an integer power of its original primitive generator. -/
theorem primitive_axis_stabilizer_eq_zpower
    (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (u : PrimitiveAxis (DeckGroup G) univ) (g : G)
    (hg : ∀ t, (g : SL(2, ℝ)) • u.axis t ∈ range u.axis) :
    ∃ n : ℤ, g = ((deckEquiv G).symm u.deck) ^ n := by
  obtain ⟨r,hr⟩ := ConvexDomain.shift_of_line_preserved G u.axis u.isometry g hg
  have hPeriod := Periods.projected_periodic_of_mem_shifts G u.axis
    (show r ∈ Periods.shifts G u.axis from ⟨g,hr⟩)
  obtain ⟨n,hn⟩ := (primitiveAxis_periodic_iff G u r).mp hPeriod
  let d := (deckEquiv G).symm u.deck
  have hd : u.deck = deckEquiv G d := ((deckEquiv G).apply_symm_apply u.deck).symm
  have hTrans (t : ℝ) : (d : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [hd,deckEquiv_apply] using u.translates t
  refine ⟨n, IsCancelSMul.right_cancel _ _ (u.axis 0) ?_⟩
  change (g : SL(2, ℝ)) • u.axis 0 = (d : SL(2, ℝ)) ^ n • u.axis 0
  rw [hr 0,zpow_smul_axis d u.axis u.period hTrans,hn]

end WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
