import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReturnTransport

/-! Evaluate both nonseparating and separating orbit masses and the weight of each type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


open Leading.Fixed.Trinion

local notation "C₀" => census hS hd i σ

variable (hr : 1 < pantsDimension S.g S.n) {L : List ℝ} (B : BoundaryList S i L)

def typeVolume (g : ℕ) (x : ℝ) (L : List ℝ) : Kind g L → ℝ
  | none => loopCutVolume g x L
  | some (k,I) => splitCutVolume g k.val (fun j => decide (j ∈ I.val)) x L

theorem typeVolume_integral (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) (k : Kind g L)
    (hk : k = none → 0 < g) :
    typeVolume g x L k =
      ∫ t, ∫ s, (insideDensity g x L k (t,s)).toReal ∂Leading.ray ∂Leading.ray := by
  rcases k with _|⟨j,I⟩
  · rw [typeVolume,loopCutVolume,ite_eq_right (hk rfl).ne']
    apply integral_congr_ae
    filter_upwards [ray_pos] with t ht
    apply integral_congr_ae
    filter_upwards [ray_pos] with s hs
    simp only [insideDensity,kindData,nonseparating,Description.content,total,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal hs.le,
      ENNReal.toReal_ofReal (physicalGap_pos hx _ _).le]
    ring
  rw [typeVolume,splitCutVolume]
  apply integral_congr_ae
  filter_upwards [ray_pos] with t ht
  apply integral_congr_ae
  filter_upwards [ray_pos] with s hs
  simp only [insideDensity,kindData,separating,Description.content,total,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal hs.le,
    ENNReal.toReal_ofReal (physicalGap_pos hx _ _).le]
  ring

theorem typeVolume_nonneg (g : ℕ) {x : ℝ} (hx : 0 < x) (L : List ℝ) (k : Kind g L) :
    0 ≤ typeVolume g x L k := by
  by_cases h : k = none → 0 < g
  · rw [typeVolume_integral g hx L k h]
    exact integral_nonneg fun _ => integral_nonneg fun _ => ENNReal.toReal_nonneg
  push Not at h
  simp [typeVolume,h.1,loopCutVolume,Nat.eq_zero_of_le_zero h.2]

theorem returnMass_type (v : returnOrbits hS hd i σ) :
    (returnMass hS hd i σ v).toReal =
      typeVolume S.g (S.L i) L (returnKind hS hd i σ hr B v) := by
  rw [typeVolume_integral _ (hS i) _ _ (returnKind_loop hS hd i σ hr B v)]
  exact returnMass_real hS hd i σ hr B v

theorem realized_type_pos (v : returnOrbits hS hd i σ) :
    0 < typeVolume S.g (S.L i) L (returnKind hS hd i σ hr B v) := by
  rw [← returnMass_type]
  exact ENNReal.toReal_pos (returnMass_pos _ _ _ _ _).ne' (returnMass_finite _ _ _ _ _)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
