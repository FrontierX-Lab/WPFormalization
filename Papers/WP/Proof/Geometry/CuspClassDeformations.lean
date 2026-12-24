import Papers.WP.Proof.Geometry.SingleCuspDeformation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Topology unitInterval

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A representative of the same original unoriented primitive parabolic
conjugacy class. No new finite label set or abstract cusp is substituted. -/
def cuspClassPrimitive (c : ParabolicCuspClass Γ) : primitiveParabolics Γ := Quotient.out c

theorem cuspClassRegionAt_representative (e : ℝ) (c : ParabolicCuspClass Γ) :
    cuspClassRegionAt Γ e c = cuspRegion Γ e (cuspClassPrimitive Γ c).val := by
  have hh := congrArg (cuspClassRegionAt Γ e) (Quotient.out_eq c)
  exact hh.symm

/-- A genuine signed SL frame constructed from the actual primitive element. -/
def cuspClassFrame (c : ParabolicCuspClass Γ) : SL(2, ℝ) :=
  (exists_nonzero_parabolic_frame Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property).choose

def cuspClassShift (c : ParabolicCuspClass Γ) : ℝ :=
  (exists_nonzero_parabolic_frame Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property).choose_spec.choose

theorem cuspClassShift_ne_zero (c : ParabolicCuspClass Γ) : cuspClassShift Γ c ≠ 0 :=
  (exists_nonzero_parabolic_frame Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property).choose_spec.choose_spec.1

theorem cuspClassFrame_form (c : ParabolicCuspClass Γ) :
    inFrame (cuspClassFrame Γ c) (cuspClassPrimitive Γ c).val = unipotent (cuspClassShift Γ c) ∨
      inFrame (cuspClassFrame Γ c) (cuspClassPrimitive Γ c).val = -unipotent (cuspClassShift Γ c) :=
  (exists_nonzero_parabolic_frame Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property).choose_spec.choose_spec.2

/-- Actual closed tails at a strict inner depth are pairwise disjoint,
because their closures lie inside disjoint original quarter cusp regions. -/
theorem cuspClassClosedTails_pairwiseDisjoint (e : ℝ) (he : 0 < e)
    (hequarter : e < 1 / 4) :
    Pairwise (fun c d : ParabolicCuspClass Γ =>
      Disjoint (closure (cuspClassRegionAt Γ e c)) (closure (cuspClassRegionAt Γ e d))) := by
  intro c d hcd
  exact (cuspClassQuarterRegions_pairwiseDisjoint Γ hcd).mono
    (closure_cuspClassRegionAt_subset_quarter Γ e he hequarter c)
    (closure_cuspClassRegionAt_subset_quarter Γ e he hequarter d)

/-- The actual jointly continuous cusp deformation for an original class,
using its constructed genuine representative and signed frame. -/
def cuspClassDeformation (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)
    (c : ParabolicCuspClass Γ) : C(I × OrbitSurface Γ, OrbitSurface Γ) :=
  singleCuspDeformation Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he hequarter

theorem cuspClassDeformation_zero (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)
    (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ) :
    cuspClassDeformation Γ e he hequarter c (0, p) = p :=
  singleCuspDeformation_zero Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
    (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he hequarter p

theorem cuspClassDeformation_fixed (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)
    (c : ParabolicCuspClass Γ) (t : I) (p : OrbitSurface Γ)
    (hp : p ∉ cuspClassRegionAt Γ e c) : cuspClassDeformation Γ e he hequarter c (t, p) = p := by
  rw [cuspClassRegionAt_representative] at hp
  exact singleCuspDeformation_fixed Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he hequarter t p hp

theorem cuspClassDeformation_one_notMem (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)
    (c : ParabolicCuspClass Γ) (p : OrbitSurface Γ) :
    cuspClassDeformation Γ e he hequarter c (1, p) ∉ cuspClassRegionAt Γ e c := by
  rw [cuspClassRegionAt_representative]
  exact singleCuspDeformation_one_notMem Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he hequarter p

/-- Moving one real cusp cannot enter a different real cusp. The separation
used is that of the whole closed tails, not only of their boundary circles. -/
theorem cuspClassDeformation_preserves_other (e : ℝ) (he : 0 < e) (hequarter : e < 1 / 4)
    (c d : ParabolicCuspClass Γ) (hcd : c ≠ d) (t : I) (p : OrbitSurface Γ)
    (hp : p ∉ cuspClassRegionAt Γ e d) :
    cuspClassDeformation Γ e he hequarter c (t, p) ∉ cuspClassRegionAt Γ e d := by
  have hd : Disjoint (closure (cuspClassRegionAt Γ e c)) (cuspClassRegionAt Γ e d) :=
    (cuspClassClosedTails_pairwiseDisjoint Γ e he hequarter hcd).mono_right subset_closure
  rw [cuspClassRegionAt_representative Γ e c] at hd
  exact singleCuspDeformation_preserves_complement Γ (cuspClassPrimitive Γ c).val
    (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
    (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e he hequarter
    t p (cuspClassRegionAt Γ e d) hd hp

end WP.Geometry.HyperbolicCusps
