import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndLabels

/-! The complete positive product relation on the original peripheral generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BorderedSource
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicMargulis

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)

open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.FiniteCut

theorem peripheral_signs (hn : 0 < n) : SignedEnds S.generator := by
  classical
  let l := classicalLift (Deck R.val) R.val.property.2
  let := classicalLift_discrete (Deck R.val) R.val.property.2
  let := classicalLift_free (Deck R.val) R.val.property.2
  let e := peripheralCuspClassEquiv R.val l S
  let _ := Fintype.ofEquiv (Fin n) e
  have h := empty_labels_balance l.group (actual_reference_native_finite_area R l)
    ⟨e ⟨0,hn⟩⟩
  refine signed_along h e.symm l.equivalence.toMonoidHom ?_
  intro i
  obtain ⟨k,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  let a := peripheralPrimitive R.val l S k
  let b := cuspClassPrimitive l.group (e k)
  have he : Quotient.mk (parabolicCuspSetoid l.group) b = Quotient.mk _ a :=
    Quotient.out_eq _
  obtain ⟨d,hd|hd⟩ := (parabolicCuspClass_eq_iff l.group b a).mp he
  · left
    refine isConj_iff.mpr ⟨l.equivalence d,?_⟩
    have hp : l.equivalence a.val = S.generator k := l.equivalence.apply_symm_apply _
    rw [← hp,hd,map_mul,map_mul,map_inv]
    rfl
  right
  refine isConj_iff.mpr ⟨l.equivalence d,?_⟩
  have hp : l.equivalence a.val = S.generator k := l.equivalence.apply_symm_apply _
  rw [← hp,hd]
  simp only [map_mul,map_inv,mul_inv_rev,inv_inv,MulEquiv.coe_toMonoidHom]
  exact mul_assoc _ _ _

theorem peripheral_product (hn : 3 ≤ n)
    (hS : ∀ i, PositiveParabolicPSL (S.generator i : PSL2)) :
    (∏ i, Abelianization.of (S.generator i)) = 1 := by
  obtain ⟨s,hs,h⟩ := peripheral_signs S (by omega)
  let k : Fin n := ⟨0,by omega⟩
  have he : s = fun _ => s k := funext fun i => equal_end_signs S hn h hS i k
  conv at h => lhs; rw [he]
  rcases Int.isUnit_iff.mp (hs k) with ht|ht
  · simpa only [ht,zpow_one] using h
  simpa only [ht,zpow_neg_one,Finset.prod_inv_distrib,inv_eq_one] using h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
