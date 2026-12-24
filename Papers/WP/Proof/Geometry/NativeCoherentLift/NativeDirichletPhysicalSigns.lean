import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Connected
import Papers.WP.Proof.Geometry.ActualPairedChordOrder
import Papers.WP.Proof.Geometry.CircularPrincipalCut
import Papers.WP.Proof.Geometry.ClosedDiskSLTangentTransport
import Papers.WP.Proof.Geometry.CompactConvexOrderedPolygon
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Papers.WP.Proof.Geometry.MappedCenterAngleSum
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCornerAngles
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletCyclicBoundary
import Papers.WP.Proof.Geometry.NativeCoherentLift.PairedPolygonSigns
import Papers.WP.Proof.Geometry.NativeCoherentLift.RealMobiusPhases

/-! On the actual paired side, the Möbius half-phase squares to the
transport of the original tangent with the reversed orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

private theorem realMobiusUnitDirection_pos_smul {a : ℝ} (ha : 0 < a) (x : ℂ) :
    realMobiusUnitDirection (a • x) = realMobiusUnitDirection x := by
  rw [Complex.real_smul, realMobiusUnitDirection_mul, show realMobiusUnitDirection (a : ℂ) = 1 by
    simp only [realMobiusUnitDirection, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    exact div_self (Complex.ofReal_ne_zero.mpr ha.ne'), one_mul]

/-- The actual reversed parameter in the unaltered original upper-plane
side. The transform is the literal selected linear representative. -/
theorem native_reversedKleinChord_projective_weight (S : SL(2, ℝ))
    (z₀ z₁ w₀ w₁ : ℍ) (h₀ : S • z₀ = w₁) (h₁ : S • z₁ = w₀) (t : I) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ S
    let A := kleinActionDenom g (klein z₀)
    let B := kleinActionDenom g (klein z₁)
    let u : I := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B
      (kleinActionDenom_pos g _ (klein_norm_lt_one z₀)) (kleinActionDenom_pos g _ (klein_norm_lt_one z₁)) t⟩
    S • kleinSegment z₀ z₁ t = kleinSegment w₀ w₁ u := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  let A := kleinActionDenom g (klein z₀)
  let B := kleinActionDenom g (klein z₁)
  let u : I := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B
    (kleinActionDenom_pos g _ (klein_norm_lt_one z₀)) (kleinActionDenom_pos g _ (klein_norm_lt_one z₁)) t⟩
  change S • kleinSegment z₀ z₁ t = kleinSegment w₀ w₁ u
  apply klein_injective
  have he := kleinAction_reversed_lineMap g (klein z₀) (klein z₁)
    (klein_norm_lt_one z₀).le (klein_norm_lt_one z₁).le t
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    ← klein_kleinSegment z₀ z₁ t, kleinAction_klein, kleinAction_klein, kleinAction_klein] at he
  change klein (S • kleinSegment z₀ z₁ t) =
    (1 - (u : ℝ)) • klein (S • z₁) + (u : ℝ) • klein (S • z₀) at he
  rwa [h₀, h₁, ← klein_kleinSegment w₀ w₁ u] at he

/-- At every original point of a paired chord, the actual linear Möbius
half-phase transports the side tangent with the original opposite sign. -/
theorem native_reversedKleinChord_tangent_phase (S : SL(2, ℝ))
    (z₀ z₁ w₀ w₁ : ℍ) (h₀ : S • z₀ = w₁) (h₁ : S • z₁ = w₀) (t : I) :
    let p := kleinSegment z₀ z₁ t
    let v := closedKleinTangentMap p (klein z₁ - klein z₀)
    let w := closedKleinTangentMap (S • p) (klein w₁ - klein w₀)
    realMobiusHalfPhase S p ^ 2 * realMobiusUnitDirection v = -realMobiusUnitDirection w := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  let A := kleinActionDenom g (klein z₀)
  let B := kleinActionDenom g (klein z₁)
  have hA : 0 < A := kleinActionDenom_pos g _ (klein_norm_lt_one z₀)
  have hB : 0 < B := kleinActionDenom_pos g _ (klein_norm_lt_one z₁)
  let u : I := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B hA hB t⟩
  let p := kleinSegment z₀ z₁ t
  let q := S • p
  let D := kleinActionDenom g (klein p)
  have hD : 0 < D := kleinActionDenom_pos g _ (klein_norm_lt_one p)
  let v := closedKleinTangentMap p (klein z₁ - klein z₀)
  let w := closedKleinTangentMap q (klein w₁ - klein w₀)
  let d := UpperHalfPlane.smulFDeriv g (p : ℂ)
  have hMove : q = kleinSegment w₀ w₁ u := native_reversedKleinChord_projective_weight S z₀ z₁ w₀ w₁ h₀ h₁ t
  have hv₀ : klein z₀ - klein p = (-(t : ℝ)) • (klein z₁ - klein z₀) := by
    change klein z₀ - klein (kleinSegment z₀ z₁ t) = _
    rw [klein_kleinSegment]
    module
  have hv₁ : klein z₁ - klein p = (1 - (t : ℝ)) • (klein z₁ - klein z₀) := by
    change klein z₁ - klein (kleinSegment z₀ z₁ t) = _
    rw [klein_kleinSegment]
    module
  have hw₀ : klein w₀ - klein q = (-(u : ℝ)) • (klein w₁ - klein w₀) := by
    rw [hMove, klein_kleinSegment]
    module
  have hw₁ : klein w₁ - klein q = (1 - (u : ℝ)) • (klein w₁ - klein w₀) := by
    rw [hMove, klein_kleinSegment]
    module
  have hSide₀ := closedKleinTangentMap_smul_endpoint S p (klein z₀) (klein_norm_lt_one z₀).le
  have hSide₁ := closedKleinTangentMap_smul_endpoint S p (klein z₁) (klein_norm_lt_one z₁).le
  have hg : (g • z₀ : ℍ) = S • z₀ := rfl
  have hg' : (g • z₁ : ℍ) = S • z₁ := rfl
  change closedKleinTangentMap q (kleinAction g (klein z₀) - klein q) =
    (D/A) • d (closedKleinTangentMap p (klein z₀ - klein p)) at hSide₀
  change closedKleinTangentMap q (kleinAction g (klein z₁) - klein q) =
    (D/B) • d (closedKleinTangentMap p (klein z₁ - klein p)) at hSide₁
  rw [kleinAction_klein, hg, h₀, hw₁, hv₀] at hSide₀
  rw [kleinAction_klein, hg', h₁, hw₀, hv₁] at hSide₁
  simp only [map_smul, smul_smul] at hSide₀ hSide₁
  change (1 - (u : ℝ)) • w = (D/A * (-(t : ℝ))) • d v at hSide₀
  change (-(u : ℝ)) • w = (D/B * (1 - (t : ℝ))) • d v at hSide₁
  have hScale₀ := congrArg (fun x : ℂ => A • x) hSide₀
  have hScale₁ := congrArg (fun x : ℂ => B • x) hSide₁
  change A • ((1 - (u : ℝ)) • w) = A • ((D / A * -(t : ℝ)) • d v) at hScale₀
  change B • (-(u : ℝ) • w) = B • ((D / B * (1 - (t : ℝ))) • d v) at hScale₁
  simp only [smul_smul, show A * (D / A * -(t : ℝ)) = D * -(t : ℝ) by field_simp [hA.ne']] at hScale₀
  simp only [smul_smul, show B * (D / B * (1 - (t : ℝ))) = D * (1 - (t : ℝ)) by field_simp [hB.ne']] at hScale₁
  let C := (1-(u : ℝ))*A+(u : ℝ)*B
  have hC : 0 < C := weightedChordDenom_pos A B hA hB u
  have he : D • d v = -C • w := by
    calc
      _ = (D * (1-(t : ℝ))) • d v - (D * -(t : ℝ)) • d v := by module
      _ = (B * -(u : ℝ)) • w - (A * (1 - (u : ℝ))) • w := by rw [← hScale₁, ← hScale₀]
      _ = -C • w := by dsimp only [C]; module
  have he' := congrArg (fun x : ℂ => D⁻¹ • x) he
  change D⁻¹ • (D • d v) = D⁻¹ • (-C • w) at he'
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hD.ne', one_smul, mul_neg, neg_smul] at he'
  have hDmul : d v = deriv (fun z : ℂ => ((S • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) p * v := by
    rw [original_real_mobius_derivative]
    have hgpos : 0 < g.val.det := by simp [g]
    simp [d, g, UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, hgpos, realMobiusFactor, mul_comm]
  change realMobiusHalfPhase S p ^ 2 * realMobiusUnitDirection v = -realMobiusUnitDirection w
  rw [← realMobius_unit_tangent_transport, ← hDmul, he', realMobiusUnitDirection_neg,
    realMobiusUnitDirection_pos_smul (mul_pos (inv_pos.mpr hD) hC)]

#print axioms native_reversedKleinChord_projective_weight
#print axioms native_reversedKleinChord_tangent_phase

end WP.V5.Stage1.CoherentLift

/-! The half-phase comparison is constant along the actual reversed
Klein parameter. Its two endpoints give the paired side signs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

private theorem continuous_real_mobius_half_phase (S : SL(2, ℝ)) :
    Continuous (realMobiusHalfPhase S) := by
  let d := realMobiusFactor S
  have hd : Continuous d := by
    have hz : Continuous (fun z : ℍ => (z : ℂ)) := UpperHalfPlane.continuous_coe
    change Continuous (fun z : ℍ =>
      (((S : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * (z : ℂ) +
        (((S : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℝ) : ℂ))
    exact (continuous_const.mul hz).add continuous_const
  have hi : Continuous (fun z : ℍ => (d z)⁻¹) := hd.inv₀ (realMobiusFactor_ne_zero S)
  exact hi.div (Complex.continuous_ofReal.comp hi.norm)
    (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      (inv_ne_zero (realMobiusFactor_ne_zero S z))))

private theorem continuous_matching_squares_quotient_constant {f g : I → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ t, g t ≠ 0)
    (hsq : ∀ t, f t ^ 2 = g t ^ 2) : f 0 / g 0 = f 1 / g 1 := by
  let q (t : I) := f t / g t
  have hq : Continuous q := hf.div hg hn
  have hR : range q ⊆ ({1, -1} : Set ℂ) := by
    rintro _ ⟨t,rfl⟩
    have he : q t ^ 2 = (1 : ℂ) ^ 2 := by
      rw [show q t = f t / g t from rfl, div_pow, hsq t,
        div_self (pow_ne_zero 2 (hn t)), one_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he
  have hFinite := (toFinite ({1, -1} : Set ℂ)).subset hR
  have hSub : (range q).Subsingleton := by
    by_contra h
    exact ((isPreconnected_range hq).infinite_of_nontrivial (not_subsingleton_iff.mp h)) hFinite
  exact hSub (mem_range_self (0 : I)) (mem_range_self (1 : I))

/-- The opposite side is read at its true reversed projective parameter.
The same scalar half-phase comparison is obtained at the two true endpoints. -/
theorem reversedKleinChord_half_phase_ratio (S : SL(2, ℝ))
    (z₀ z₁ w₀ w₁ : ℍ) (h₀ : S • z₀ = w₁) (h₁ : S • z₁ = w₀)
    (H K : C(I, Circle))
    (hH : ∀ t, (H t : ℂ)^2 = realMobiusUnitDirection
      (closedKleinTangentMap (kleinSegment z₀ z₁ t) (klein z₁ - klein z₀)))
    (hK : ∀ t, (K t : ℂ)^2 = realMobiusUnitDirection
      (closedKleinTangentMap (kleinSegment w₀ w₁ t) (klein w₁ - klein w₀))) :
    (realMobiusHalfPhase S z₀ * (H 0 : ℂ)) / (Complex.I * (K 1 : ℂ)) =
      (realMobiusHalfPhase S z₁ * (H 1 : ℂ)) / (Complex.I * (K 0 : ℂ)) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  let A := kleinActionDenom g (klein z₀)
  let B := kleinActionDenom g (klein z₁)
  have hA : 0 < A := kleinActionDenom_pos g _ (klein_norm_lt_one z₀)
  have hB : 0 < B := kleinActionDenom_pos g _ (klein_norm_lt_one z₁)
  let q (t : I) : I := ⟨reverseChordWeight A B t, reverseChordWeight_mem A B hA hB t⟩
  have hq : Continuous q := by
    let p (t : I) := (1 - (t : ℝ)) * A
    have hp : Continuous p := (continuous_const.sub continuous_subtype_val).mul continuous_const
    have hd : Continuous (fun t : I => p t + (t : ℝ) * B) :=
      hp.add (continuous_subtype_val.mul continuous_const)
    exact (hp.div hd fun t => (weightedChordDenom_pos A B hA hB t).ne').subtype_mk _
  have hq₀ : q 0 = 1 := by
    apply Subtype.ext
    change ((1 - 0) * A / ((1 - 0) * A + 0 * B) : ℝ) = 1
    simp [hA.ne']
  have hq₁ : q 1 = 0 := by
    apply Subtype.ext
    change ((1 - 1) * A / ((1 - 1) * A + 1 * B) : ℝ) = 0
    simp
  have hc : Continuous (fun t : I => kleinSegment z₀ z₁ t) :=
    (continuous_kleinSegment z₀).comp (continuous_const.prodMk continuous_id)
  let f (t : I) := realMobiusHalfPhase S (kleinSegment z₀ z₁ t) * (H t : ℂ)
  let k (t : I) := Complex.I * (K (q t) : ℂ)
  have hf : Continuous f := ((continuous_real_mobius_half_phase S).comp hc).mul
    (continuous_subtype_val.comp H.continuous)
  have hk : Continuous k := continuous_const.mul ((continuous_subtype_val.comp K.continuous).comp hq)
  have hn (t : I) : k t ≠ 0 := mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _)
  have hs (t : I) : f t ^ 2 = k t ^ 2 := by
    have hMove : S • kleinSegment z₀ z₁ t = kleinSegment w₀ w₁ (q t) :=
      native_reversedKleinChord_projective_weight S z₀ z₁ w₀ w₁ h₀ h₁ t
    have ht := native_reversedKleinChord_tangent_phase S z₀ z₁ w₀ w₁ h₀ h₁ t
    change realMobiusHalfPhase S (kleinSegment z₀ z₁ t) ^ 2 *
      realMobiusUnitDirection (closedKleinTangentMap (kleinSegment z₀ z₁ t) (klein z₁ - klein z₀)) =
      -realMobiusUnitDirection (closedKleinTangentMap (S • kleinSegment z₀ z₁ t) (klein w₁ - klein w₀)) at ht
    dsimp only [f,k]
    rw [mul_pow, mul_pow, Complex.I_sq, hH t, hK (q t), neg_one_mul, ← hMove]
    exact ht
  have he := continuous_matching_squares_quotient_constant hf hk hn hs
  have hf₀ : f 0 = realMobiusHalfPhase S z₀ * (H 0 : ℂ) :=
    congrArg (fun z : ℍ => realMobiusHalfPhase S z * (H 0 : ℂ)) (kleinSegment_zero z₀ z₁)
  have hf₁ : f 1 = realMobiusHalfPhase S z₁ * (H 1 : ℂ) :=
    congrArg (fun z : ℍ => realMobiusHalfPhase S z * (H 1 : ℂ)) (kleinSegment_one z₀ z₁)
  have hk₀ : k 0 = Complex.I * (K 1 : ℂ) :=
    congrArg (fun t : I => Complex.I * (K t : ℂ)) hq₀
  have hk₁ : k 1 = Complex.I * (K 0 : ℂ) :=
    congrArg (fun t : I => Complex.I * (K t : ℂ)) hq₁
  calc
    _ = f 0 / k 0 := (congrArg₂ (fun a b : ℂ => a / b) hf₀ hk₀).symm
    _ = f 1 / k 1 := he
    _ = _ := congrArg₂ (fun a b : ℂ => a / b) hf₁ hk₁

#print axioms reversedKleinChord_half_phase_ratio

end WP.V5.Stage1.CoherentLift

/-! The two literal side signs are compared on the original compact
Dirichlet polygon, using the actual paired points and actual lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N

/-- The half-angle signs at each original inverse side pair have the
literal correspondence to the two endpoint signs of the original sides. -/
theorem nativeDirichlet_paired_half_signs
    (L : Fin N → SL(2, ℝ)) (hL : ∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (hInv : ∀ i, L (τ i) = (L i)⁻¹)
    (U B s ε : Fin N → ℂ) (hB : ∀ i, B i ≠ 0) (hε : ∀ i, ε i ≠ 0)
    (hs : ∀ i, (s i)^2 = 1) (H : Fin N → C(I, Circle))
    (hStart : ∀ i, (H i 0 : ℂ) = U i)
    (hEnd : ∀ i, (H i 1 : ℂ) = ε i * (B (ρ i) / Complex.I))
    (hCircle : ∀ i t, (H i t : ℂ)^2 = realMobiusUnitDirection
      (closedKleinTangentMap (kleinSegment (v i) (v (ρ i)) t) (klein (v (ρ i)) - klein (v i))))
    (hCorner : ∀ i, realMobiusHalfPhase (L i) (v i) * U i = s i * B (ν i))
    (i : Fin N) : s i * s (τ i) = -(ε i * ε (τ i)) := by
  have hAction (z : ℍ) : L i • z = (a i)⁻¹ • z := by
    change L i • z = (((a i)⁻¹ : Γ) : PSL2) • z
    rw [← hL i, mk_smul]
  have h₀ : L i • v i = v (ρ (τ i)) :=
    (hAction _).trans (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).1
  have h₁ : L i • v (ρ i) = v (τ i) :=
    (hAction _).trans (nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i).2
  have hInverse : realMobiusHalfPhase (L i) (v (ρ i)) * realMobiusHalfPhase (L (τ i)) (v (τ i)) = 1 := by
    calc
      _ = realMobiusHalfPhase (L (τ i)) (L i • v (ρ i)) * realMobiusHalfPhase (L i) (v (ρ i)) := by
        rw [h₁, mul_comm]
      _ = realMobiusHalfPhase (L (τ i) * L i) (v (ρ i)) :=
        (realMobiusHalfPhase_mul _ _ _).symm
      _ = 1 := by rw [hInv, inv_mul_cancel, realMobiusHalfPhase_one]
  have hOpposite : ν (τ i) = ρ i := by
    change ρ (τ (τ i)) = ρ i
    exact congrArg ρ (nativeDirichletCyclicPairing_involutive hTF F hModel hCompact hCenter i)
  have hRatio := reversedKleinChord_half_phase_ratio (L i) (v i) (v (ρ i)) (v (τ i))
    (v (ρ (τ i))) h₀ h₁ (H i) (H (τ i)) (hCircle i) (hCircle (τ i))
  rw [hStart i, hStart (τ i), hEnd i, hEnd (τ i)] at hRatio
  exact opposite_side_half_sign_relation _ _ _ _ _ _ _ _ _ _ _ (hB (ν i))
    ((hStart (τ i)) ▸ Circle.coe_ne_zero _) (hε (τ i)) (hs (τ i)) (hCorner i)
    (hOpposite ▸ hCorner (τ i)) hInverse hRatio

#print axioms nativeDirichlet_paired_half_signs

end WP.V5.Stage1.CoherentLift

/-! The true oriented Klein boundary tangents lie on the positive side of
the radial direction, including actual corner interpolations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set InnerProductGeometry

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.FiniteHalfspaces
open WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicGaussBonnet

variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hK : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))

include hK

/-- At every point along an original straight cyclic side, the determinant
of the outgoing radial direction and the positively oriented tangent is positive. -/
theorem orderedAffineVertex_radial_tangent_cross_pos (i : Fin (affineVertices f).card) (t : unitInterval) :
    let p := orderedAffineVertex f c hc i
    let q := orderedAffineVertex f c hc (finRotate (affineVertices f).card i)
    0 < cross ((1 - (t : ℝ)) • p + (t : ℝ) • q - c) (q - p) := by
  let p := orderedAffineVertex f c hc i
  let q := orderedAffineVertex f c hc (finRotate (affineVertices f).card i)
  have h : 0 < orient p q c := orderedAffineVertex_center_left f hK c hc i
  have he : cross ((1 - (t : ℝ)) • p + (t : ℝ) • q - c) (q - p) = orient p q c := by
    simp only [cross, orient, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  change 0 < cross ((1 - (t : ℝ)) • p + (t : ℝ) • q - c) (q - p)
  rwa [he]

/-- At a true vertex, the short interpolation of its incoming and outgoing
actual cyclic tangents stays in the same open radial half-plane. -/
theorem orderedAffineVertex_radial_corner_cross_pos (i : Fin (affineVertices f).card) (t : unitInterval) :
    let p := orderedAffineVertex f c hc
    let next := finRotate (affineVertices f).card
    0 < cross (p i - c) ((1 - (t : ℝ)) • (p i - p (next.symm i)) + (t : ℝ) • (p (next i) - p i)) := by
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  have h₀ : 0 < cross (p i - c) (p i - p (next.symm i)) := by
    have h' := orderedAffineVertex_radial_tangent_cross_pos f hK c hc (next.symm i) (1 : unitInterval)
    simpa only [p, next, Equiv.apply_symm_apply, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_smul, one_smul,
      zero_add] using h'
  have h₁ : 0 < cross (p i - c) (p (next i) - p i) := by
    have h' := orderedAffineVertex_radial_tangent_cross_pos f hK c hc i (0 : unitInterval)
    simpa only [p, next, show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero] using h'
  change 0 < cross (p i - c) ((1 - (t : ℝ)) • (p i - p (next.symm i)) + (t : ℝ) • (p (next i) - p i))
  rw [cross_add_right, cross_smul_right, cross_smul_right]
  have hₘ : 0 < min (cross (p i - c) (p i - p (next.symm i))) (cross (p i - c) (p (next i) - p i)) :=
    lt_min h₀ h₁
  have hl := mul_le_mul_of_nonneg_left (min_le_left (cross (p i - c) (p i - p (next.symm i)))
    (cross (p i - c) (p (next i) - p i))) (sub_nonneg.mpr t.property.2)
  have hr := mul_le_mul_of_nonneg_left (min_le_right (cross (p i - c) (p i - p (next.symm i)))
    (cross (p i - c) (p (next i) - p i))) t.property.1
  linarith only [hₘ, hl, hr]

/-- The positive principal arguments of the genuine radial quotients sum
to exactly one turn along the same ordered convex boundary. -/
theorem orderedAffineVertex_radial_arg_gap_sum :
    ∑ i, ((orderedAffineVertex f c hc (finRotate (affineVertices f).card i) - c) /
      (orderedAffineVertex f c hc i - c)).arg = 2 * Real.pi := by
  let p := orderedAffineVertex f c hc
  let n := (affineVertices f).card
  let ρ := finRotate n
  have h := centerMap_center_angle_sum (three_le_affineVertices f hK c hc) p
    (orderedAffineVertex_strictConvexCycle f hK c hc) c (orderedAffineVertex_center_left f hK c hc)
    (LinearMap.id : ℂ →ₗ[ℝ] ℂ) Function.injective_id
  have hs : ∑ i, angle (p i - c) (p (ρ i) - c) = 2 * Real.pi := by
    simpa only [LinearMap.id_apply] using h
  have he (i : Fin n) : angle (p i - c) (p (ρ i) - c) = ((p (ρ i) - c) / (p i - c)).arg := by
    rw [angle_comm, Complex.angle_eq_abs_arg (orderedAffineVertex_ne_center f c hc (ρ i))
      (orderedAffineVertex_ne_center f c hc i),
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr (orderedAffineVertex_gap_im_pos f hK c hc i).le)]
  simpa only [he] using hs

/-- The half-angle product for the actual cyclic radial quotients is the
negative unit in the original complex tangent plane. -/
theorem orderedAffineVertex_radial_half_turn_product :
    ∏ i, Complex.exp ((((orderedAffineVertex f c hc (finRotate (affineVertices f).card i) - c) /
      (orderedAffineVertex f c hc i - c)).arg / 2 : ℝ) * Complex.I) = -1 := by
  classical
  let n := (affineVertices f).card
  let p := orderedAffineVertex f c hc
  let θ (i : Fin n) := ((p (finRotate n i) - c) / (p i - c)).arg
  change (∏ i, Complex.exp ((↑(θ i / 2) : ℂ) * Complex.I)) = -1
  have hs : (∑ i, θ i / 2) = Real.pi := by
    rw [← Finset.sum_div, show (∑ i, θ i) = 2 * Real.pi from orderedAffineVertex_radial_arg_gap_sum f hK c hc]
    ring
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.exp_pi_mul_I]

#print axioms orderedAffineVertex_radial_tangent_cross_pos
#print axioms orderedAffineVertex_radial_corner_cross_pos
#print axioms orderedAffineVertex_radial_half_turn_product

end WP.V5.Stage1.CoherentLift

/-! Continuous tangent phases of the actual Klein side curves, ranging
from the Euclidean segment to the original upper-plane curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Topology Metric
open scoped UpperHalfPlane unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

/-- The same complex unit vector, viewed as a point of Mathlib's circle. -/
def normalizedComplexCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨realMobiusUnitDirection z, mem_sphere_zero_iff_norm.mpr (norm_realMobiusUnitDirection hz)⟩

@[simp] theorem normalizedComplexCircle_coe (z : ℂ) (hz : z ≠ 0) :
    (normalizedComplexCircle z hz : ℂ) = realMobiusUnitDirection z := rfl

theorem continuous_normalizedComplexCircle {A : Type*} [TopologicalSpace A] {f : A → ℂ}
    (hf : Continuous f) (hn : ∀ a, f a ≠ 0) : Continuous (fun a => normalizedComplexCircle (f a) (hn a)) := by
  exact (hf.div (Complex.continuous_ofReal.comp hf.norm)
    (fun a => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn a)))).subtype_mk _

/-- Normalizing a complex product preserves the literal circle product. -/
theorem normalizedComplexCircle_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedComplexCircle (x*y) (mul_ne_zero hx hy) = normalizedComplexCircle x hx * normalizedComplexCircle y hy := by
  apply Subtype.ext
  exact realMobiusUnitDirection_mul x y

/-- Principal half-angle. Continuity is used only in the slit plane or in
its open upper half-plane subset. -/
def principalComplexHalfAngle (z : ℂ) : Circle := Circle.exp (z.arg / 2)

theorem principalComplexHalfAngle_sq {z : ℂ} (hz : z ≠ 0) :
    (principalComplexHalfAngle z)^2 = normalizedComplexCircle z hz := by
  unfold principalComplexHalfAngle
  rw [pow_two, ← Circle.exp_add, show z.arg / 2 + z.arg / 2 = z.arg by ring]
  apply Subtype.ext
  change Complex.exp ((z.arg : ℂ) * Complex.I) = z / (‖z‖ : ℂ)
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem continuousOn_principalComplexHalfAngle : ContinuousOn principalComplexHalfAngle Complex.slitPlane :=
  Circle.exp.continuous.comp_continuousOn (Complex.continuousOn_arg.div_const _)

set_option backward.isDefEq.respectTransparency true in
/-- Jointly continuous actual side tangent phases before and after returning
from the original Klein coordinates. -/
def nativeKleinSideTangentPhase (z₀ z₁ : ℍ) (hne : z₀ ≠ z₁) : C(I × I, Circle) := by
  let v := klein z₁ - klein z₀
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hne (klein_injective h.symm)
  let Q (q : I × I) : I × ℍ × ℂ := (q.1, kleinSegment z₀ z₁ q.2, v)
  have hk₀ : Continuous (fun t : I => (z₁, t)) := continuous_const.prodMk continuous_id
  have hk : Continuous (fun t : I => kleinSegment z₀ z₁ t) := (continuous_kleinSegment z₀).comp hk₀
  have h₁ : Continuous (Prod.fst : I × I → I) := continuous_fst
  have h₂ : Continuous (Prod.snd : I × I → I) := continuous_snd
  have hvC : Continuous (fun _ : I × I => v) := continuous_const
  have hQ : Continuous Q := h₁.prodMk ((hk.comp h₂).prodMk hvC)
  let F (q : I × I) : ℂ := nativeKleinTangentHomotopy (Q q).1 (Q q).2.1 (Q q).2.2
  have hNZ (q : I × I) : F q ≠ 0 := nativeKleinTangentHomotopy_ne_zero _ _ hv
  have hF : Continuous F := continuous_nativeKleinTangentHomotopy.comp hQ
  exact ⟨fun q => normalizedComplexCircle (F q) (hNZ q), continuous_normalizedComplexCircle hF hNZ⟩

/-- At homotopy 0, the same side carries its constant Euclidean tangent. -/
theorem nativeKleinSideTangentPhase_zero (z₀ z₁ : ℍ) (hne : z₀ ≠ z₁) (t : I) :
    (nativeKleinSideTangentPhase z₀ z₁ hne (0, t) : ℂ) = realMobiusUnitDirection (klein z₁ - klein z₀) := by
  change realMobiusUnitDirection (nativeKleinTangentHomotopy 0 (kleinSegment z₀ z₁ t) _) = _
  rw [nativeKleinTangentHomotopy_zero]

/-- At homotopy 1, the phase is the direction of the actual original
inverse-Klein side derivative, with its given parameter. -/
theorem nativeKleinSideTangentPhase_one (z₀ z₁ : ℍ) (hne : z₀ ≠ z₁) (t : I) :
    (nativeKleinSideTangentPhase z₀ z₁ hne (1, t) : ℂ) =
      realMobiusUnitDirection (deriv (fun u : ℝ => inverseKlein (klein z₀ + u • (klein z₁ - klein z₀))) t.val) := by
  change realMobiusUnitDirection (nativeKleinTangentHomotopy 1 (kleinSegment z₀ z₁ t) (klein z₁-klein z₀)) = _
  rw [nativeKleinTangentHomotopy_one]
  congr 1
  symm
  apply HasDerivAt.deriv
  apply hasDerivAt_closedKleinInverse_curve
  · simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (t : ℝ)).smul_const (klein z₁ - klein z₀ : ℂ)).const_add (klein z₀)
  · rw [klein_kleinSegment]
    module

#print axioms principalComplexHalfAngle_sq
#print axioms nativeKleinSideTangentPhase_one

end WP.V5.Stage1.CoherentLift

/-! Continuous half-angle transport along an interval, with the original
choice of sign at the starting point. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped unitInterval

namespace WP.V5.Stage1.CoherentLift

/-- Lift an actual circle-valued path to a continuous square root with
its prescribed half-angle at the starting point. -/
theorem exists_circle_half_angle (p : C(I, Circle)) (u : Circle) (hu : u^2 = p 0) :
    ∃ q : C(I, Circle), q 0 = u ∧ ∀ t, (q t)^2 = p t := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective u
  have h0 : p 0 = Circle.exp (2*α) := by
    rw [two_mul, Circle.exp_add, hα, ← pow_two]
    exact hu.symm
  let cov := Circle.isCoveringMap_exp
  let Θ := cov.liftPath p (2*α) h0
  let q : C(I, Circle) := ⟨fun t => Circle.exp (Θ t / 2), Circle.exp.continuous.comp (Θ.continuous.div_const _)⟩
  refine ⟨q, ?_, fun t => ?_⟩
  · change Circle.exp (Θ 0 / 2) = u
    rw [show Θ 0 = 2*α from cov.liftPath_zero p (2*α) h0, show (2*α)/2 = α by ring, hα]
  · change (Circle.exp (Θ t / 2))^2 = p t
    rw [pow_two, ← Circle.exp_add, show Θ t / 2 + Θ t / 2 = Θ t by ring]
    exact congrFun (cov.liftPath_lifts p (2*α) h0) t

/-- The two choices of continuous half-angle never switch sign along an
interval. Their initial agreement forces their literal equality. -/
theorem circle_half_angle_unique (q q' : C(I, Circle)) (h0 : q 0 = q' 0)
    (h : ∀ t, (q t)^2 = (q' t)^2) : q = q' := by
  let f (t : I) := ((q t : Circle) : ℂ) / (q' t : ℂ)
  have hn (t : I) : (q' t : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hf : Continuous f := (continuous_subtype_val.comp q.continuous).div
    (continuous_subtype_val.comp q'.continuous) hn
  have hRange : range f ⊆ ({1, -1} : Set ℂ) := by
    rintro _ ⟨t, rfl⟩
    have he : (q t : ℂ)^2 = (q' t : ℂ)^2 := by
      simpa only [Circle.coe_pow] using congrArg (fun a : Circle => (a : ℂ)) (h t)
    have hs : f t ^ 2 = (1 : ℂ) ^ 2 := by
      change ((q t : ℂ) / (q' t : ℂ))^2 = _
      rw [div_pow, he, div_self (pow_ne_zero 2 (hn t)), one_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hs
  have hFinite : (range f).Finite := (toFinite _).subset hRange
  have hSub : (range f).Subsingleton := by
    by_contra hn'
    exact ((isPreconnected_range hf).infinite_of_nontrivial (not_subsingleton_iff.mp hn')) hFinite
  have hF0 : f 0 = 1 := by
    change (q 0 : ℂ) / (q' 0 : ℂ) = 1
    rw [h0, div_self (hn 0)]
  ext t
  have hEq := (hSub (mem_range_self t) (mem_range_self (0 : I))).trans hF0
  change (q t : ℂ) / (q' t : ℂ) = 1 at hEq
  exact (div_eq_one_iff_eq (hn t)).mp hEq

#print axioms exists_circle_half_angle
#print axioms circle_half_angle_unique

end WP.V5.Stage1.CoherentLift

/-! Half-angle endpoint signs for the same continuously deforming path with
prescribed continuous half-angles at both ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped unitInterval

namespace WP.V5.Stage1.CoherentLift

/-- The endpoint sign in a half-angle transport is preserved under a
continuous path deformation with continuously chosen endpoint roots. -/
theorem circle_half_angle_path_homotopy (P : C(I × I, Circle)) (a b : C(I, Circle))
    (ha : ∀ s : I, (a s)^2 = P (s, 0)) (hb : ∀ s : I, (b s)^2 = P (s, 1)) :
    ∃ H : C(I × I, Circle), (∀ s, H (s, 0) = a s) ∧ (∀ x, (H x)^2 = P x) ∧
      ∀ s : I, (H (s, 1) : ℂ) / (b s : ℂ) = (H (0, 1) : ℂ) / (b 0 : ℂ) := by
  obtain ⟨α, hα⟩ := Circle.exp_surjective (a 0)
  let cov := Circle.isCoveringMap_exp
  let φ := cov.liftPath a α hα.symm
  let φ₂ : C(I, ℝ) := ⟨fun s => 2 * φ s, φ.continuous.const_mul 2⟩
  let S : C(I × I, I × I) := ⟨Prod.swap, continuous_swap⟩
  let Q := P.comp S
  have hQ (s : I) : Q (0, s) = Circle.exp (φ₂ s) := by
    have hφ := congrFun (cov.liftPath_lifts a α hα.symm) s
    change P (s, 0) = Circle.exp (2 * φ s)
    rw [two_mul, Circle.exp_add, show Circle.exp (φ s) = a s from hφ, ← pow_two]
    exact (ha s).symm
  let θ := cov.liftHomotopy Q φ₂ hQ
  let H : C(I × I, Circle) := ⟨fun x => Circle.exp (θ (x.2, x.1) / 2),
    Circle.exp.continuous.comp ((θ.continuous.comp continuous_swap).div_const _)⟩
  have hH (x : I × I) : (H x)^2 = P x := by
    change (Circle.exp (θ (x.2, x.1) / 2))^2 = P x
    rw [pow_two, ← Circle.exp_add, show θ (x.2, x.1) / 2 + θ (x.2, x.1) / 2 = θ (x.2, x.1) by ring]
    exact congrFun (cov.liftHomotopy_lifts Q φ₂ hQ) (x.2, x.1)
  refine ⟨H, ?_, hH, ?_⟩
  · intro s
    change Circle.exp (θ (0, s) / 2) = a s
    rw [show θ (0, s) = φ₂ s from cov.liftHomotopy_zero Q φ₂ hQ s,
      show φ₂ s / 2 = φ s by change 2 * φ s / 2 = φ s; ring]
    exact congrFun (cov.liftPath_lifts a α hα.symm) s
  · let sig (s : I) := (H (s, 1) : ℂ) / (b s : ℂ)
    have hNZ (s : I) : (b s : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have hOne : Continuous (fun s : I => (s, (1 : I))) := continuous_id.prodMk continuous_const
    have hSig : Continuous sig :=
      ((continuous_subtype_val.comp H.continuous).comp hOne).div (continuous_subtype_val.comp b.continuous) hNZ
    have hSub : range sig ⊆ ({1, -1} : Set ℂ) := by
      rintro _ ⟨s, rfl⟩
      have hSq : (H (s, 1) : ℂ)^2 = (b s : ℂ)^2 := by
        simpa only [Circle.coe_pow] using congrArg (fun x : Circle => (x : ℂ))
          ((hH (s, 1)).trans (hb s).symm)
      have he : sig s^2 = (1 : ℂ)^2 := by
        change ((H (s, 1) : ℂ) / (b s : ℂ))^2 = _
        rw [div_pow, hSq, div_self (pow_ne_zero 2 (hNZ s)), one_pow]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp he
    have hFinite : (range sig).Finite := (toFinite _).subset hSub
    have hSingle : (range sig).Subsingleton := by
      by_contra hn
      exact ((isPreconnected_range hSig).infinite_of_nontrivial (not_subsingleton_iff.mp hn)) hFinite
    exact fun s => hSingle (mem_range_self s) (mem_range_self (0 : I))

#print axioms circle_half_angle_path_homotopy

end WP.V5.Stage1.CoherentLift

/-! The exact Euclidean initial half-angle transport around the same
ordered Klein polygon. Its endpoint factors multiply to the negative unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped BigOperators unitInterval

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.FiniteHalfspaces
open WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors

/-- Principal half-angle respects the quotient whenever the difference
of the two actual arguments lies in its branch interval. -/
theorem principalComplexHalfAngle_div_of_short {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : -Real.pi < x.arg - y.arg) (hr : x.arg - y.arg ≤ Real.pi) :
    principalComplexHalfAngle (x/y) = principalComplexHalfAngle x / principalComplexHalfAngle y := by
  unfold principalComplexHalfAngle
  rw [arg_div_principal_cut x y hx hy, if_neg hr.not_gt, if_neg hl.not_ge,
    show (x.arg-y.arg)/2 = x.arg/2-y.arg/2 by ring, Circle.exp_sub]

private theorem div_im_pos_of_cross_pos {x y : ℂ} (hy : y ≠ 0) (h : 0 < cross y x) :
    0 < (x / y).im := by
  rw [Complex.div_im, ← sub_div]
  apply div_pos ?_ (Complex.normSq_pos.mpr hy)
  simpa only [cross, mul_comm] using h

private theorem principalComplexHalfAngle_div_of_im_pos {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    principalComplexHalfAngle (x/y) = principalComplexHalfAngle x / principalComplexHalfAngle y := by
  have hx0 := Complex.arg_nonneg_iff.mpr hx.le
  have hy0 := Complex.arg_nonneg_iff.mpr hy.le
  have hxp : x.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hx.ne')
  have hyp : y.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hy.ne')
  refine principalComplexHalfAngle_div_of_short (fun he => hx.ne' (by simp [he])) (fun he => hy.ne' (by simp [he])) ?_ ?_
  · linarith only [hx0, hyp]
  · linarith only [hxp, hy0]

private theorem principalComplexHalfAngle_neg_inv_mul {z : ℂ} (hz : 0 < z.im) :
    principalComplexHalfAngle (-z⁻¹) * principalComplexHalfAngle z = Circle.exp (Real.pi/2) := by
  have hz' : z ≠ 0 := fun h => hz.ne' (by simp [h])
  have hi : z⁻¹.im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr hz')
  have harg : z.arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')).ne
  unfold principalComplexHalfAngle
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, Complex.arg_inv, if_neg harg, ← Circle.exp_add]
  congr 1
  ring

variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hK : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))

def euclideanTangentSide (i : Fin (affineVertices f).card) : ℂ :=
  orderedAffineVertex f c hc (finRotate (affineVertices f).card i) - orderedAffineVertex f c hc i

private def euclideanRadial (i : Fin (affineVertices f).card) : ℂ := orderedAffineVertex f c hc i - c

/-- An explicit square root of the Euclidean outgoing tangent phase at an
actual ordered vertex, with the radial reference also chosen literally. -/
def nativeEuclideanOutgoingHalf (i : Fin (affineVertices f).card) : Circle :=
  principalComplexHalfAngle (euclideanRadial f c hc i) *
    principalComplexHalfAngle (euclideanTangentSide f c hc i / euclideanRadial f c hc i)

/-- The analogous incoming phase, using the same radial normalization. -/
def nativeEuclideanIncomingHalf (i : Fin (affineVertices f).card) : Circle :=
  principalComplexHalfAngle (euclideanRadial f c hc i) *
    principalComplexHalfAngle (euclideanTangentSide f c hc ((finRotate (affineVertices f).card).symm i) /
      euclideanRadial f c hc i)

private theorem nativeEuclideanHalf_sq_aux {a x : ℂ} (ha : a ≠ 0) (hx : x ≠ 0) :
    (principalComplexHalfAngle a * principalComplexHalfAngle (x/a))^2 = normalizedComplexCircle x hx := by
  rw [mul_pow, principalComplexHalfAngle_sq ha, principalComplexHalfAngle_sq (div_ne_zero hx ha),
    ← normalizedComplexCircle_mul ha (div_ne_zero hx ha)]
  apply Circle.ext
  simp only [normalizedComplexCircle_coe]
  rw [mul_comm a (x/a), div_mul_cancel₀ _ ha]

theorem nativeEuclideanOutgoingHalf_sq (i : Fin (affineVertices f).card) :
    (nativeEuclideanOutgoingHalf f c hc i)^2 = normalizedComplexCircle (euclideanTangentSide f c hc i)
      (sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc i).symm) :=
  nativeEuclideanHalf_sq_aux (orderedAffineVertex_ne_center f c hc i)
    (sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc i).symm)

theorem nativeEuclideanIncomingHalf_sq (i : Fin (affineVertices f).card) :
    let j := (finRotate (affineVertices f).card).symm i
    (nativeEuclideanIncomingHalf f c hc i)^2 = normalizedComplexCircle (euclideanTangentSide f c hc j)
      (sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc j).symm) :=
  nativeEuclideanHalf_sq_aux (orderedAffineVertex_ne_center f c hc i)
    (sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc _).symm)

include hK in
/-- Since the Euclidean tangent along each side is constant, its half-angle
transport is the literal outgoing root. The relative endpoint signs around
this original polygon multiply to minus one. -/
theorem nativeEuclideanSideHalfSign_product :
    ∏ i, ((nativeEuclideanOutgoingHalf f c hc i : ℂ) /
      (nativeEuclideanIncomingHalf f c hc (finRotate (affineVertices f).card i) : ℂ)) = -1 := by
  classical
  let n := (affineVertices f).card
  let ρ := finRotate n
  let r := euclideanRadial f c hc
  let E := euclideanTangentSide f c hc
  let U := nativeEuclideanOutgoingHalf f c hc
  let V := nativeEuclideanIncomingHalf f c hc
  let A (i : Fin n) := principalComplexHalfAngle (r i)
  have hR (i : Fin n) : r i ≠ 0 := orderedAffineVertex_ne_center f c hc i
  have hE (i : Fin n) : E i ≠ 0 := sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc i).symm
  have hRel (i : Fin n) : (U i : ℂ) / (V (ρ i) : ℂ) =
      ((A i : ℂ) / (A (ρ i) : ℂ)) * (principalComplexHalfAngle (r (ρ i) / r i) : ℂ) := by
    have hLeft : 0 < (E i / r i).im := div_im_pos_of_cross_pos (hR i) (by
      have h := orderedAffineVertex_radial_tangent_cross_pos f hK c hc i (0 : I)
      simpa only [r, E, ρ, n, euclideanRadial, euclideanTangentSide, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero] using h)
    have hRight : 0 < (E i / r (ρ i)).im := div_im_pos_of_cross_pos (hR (ρ i)) (by
      have h := orderedAffineVertex_radial_tangent_cross_pos f hK c hc i (1 : I)
      simpa only [r, E, ρ, n, euclideanRadial, euclideanTangentSide, show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_smul, one_smul, zero_add] using h)
    have hFactor := principalComplexHalfAngle_div_of_im_pos hLeft hRight
    have hEq : (E i / r i) / (E i / r (ρ i)) = r (ρ i) / r i := by
      field_simp [hR i, hR (ρ i), hE i]
    rw [hEq] at hFactor
    change ((A i * principalComplexHalfAngle (E i / r i) : Circle) : ℂ) /
      ((A (ρ i) * principalComplexHalfAngle (E (ρ.symm (ρ i)) / r (ρ i)) : Circle) : ℂ) = _
    have hFactor' := congrArg ((↑) : Circle → ℂ) hFactor
    rw [Circle.coe_div] at hFactor'
    rw [ρ.symm_apply_apply, Circle.coe_mul, Circle.coe_mul, mul_div_mul_comm, ← hFactor']
  change (∏ i, (U i : ℂ) / (V (ρ i) : ℂ)) = -1
  simp_rw [hRel]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Equiv.prod_comp ρ (fun i => (A i : ℂ)),
    div_self (Finset.prod_ne_zero_iff.mpr fun i _ => Circle.coe_ne_zero (A i)), one_mul]
  simpa only [principalComplexHalfAngle, Circle.coe_exp, r, euclideanRadial, ρ, n] using
    orderedAffineVertex_radial_half_turn_product f hK c hc

include hK in
/-- The original Euclidean incoming root is the outgoing root rotated by
half the actual interior corner angle, then by the negative quarter-turn. -/
theorem nativeEuclideanIncomingHalf_mul_quarter (i : Fin (affineVertices f).card) :
    let E := euclideanTangentSide f c hc
    let prev := (finRotate (affineVertices f).card).symm i
    nativeEuclideanIncomingHalf f c hc i * Circle.exp (Real.pi/2) = nativeEuclideanOutgoingHalf f c hc i *
      principalComplexHalfAngle (-E prev / E i) := by
  let n := (affineVertices f).card
  let ρ := finRotate n
  let p := orderedAffineVertex f c hc
  let r := euclideanRadial f c hc
  let E := euclideanTangentSide f c hc
  let j := ρ.symm i
  have hR : r i ≠ 0 := orderedAffineVertex_ne_center f c hc i
  have hE (k : Fin n) : E k ≠ 0 := sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc k).symm
  have hPrevNext : j ≠ i ∧ j ≠ ρ i := by
    have hAux (N : ℕ) (hN : 3 ≤ N) (k : Fin N) :
        (finRotate N).symm k ≠ k ∧ (finRotate N).symm k ≠ finRotate N k := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
      have hN' : N = m + 3 := by omega
      clear hm
      subst N
      exact WP.Geometry.HyperbolicGaussBonnet.centerMap_rotate_prev_distinct k
    exact hAux n (three_le_affineVertices f hK c hc) i
  have hZ : 0 < (E i / E j).im := div_im_pos_of_cross_pos (hE j) (by
    have hv := orderedAffineVertex_strictConvexCycle f hK c hc i j hPrevNext.1 hPrevNext.2
    have hp : E j = p i - p j := by
      change p (ρ j) - p j = _
      rw [ρ.apply_symm_apply]
    rw [hp]
    change 0 < cross (p i - p j) (p (ρ i) - p i)
    have he : cross (p i - p j) (p (ρ i) - p i) = orient (p i) (p (ρ i)) (p j) := by
      simp only [cross, orient, Complex.sub_re, Complex.sub_im]
      ring
    exact he.symm ▸ hv)
  have hRI : 0 < (E j / r i).im := div_im_pos_of_cross_pos hR (by
    have h := orderedAffineVertex_radial_tangent_cross_pos f hK c hc j (1 : I)
    have hMove : finRotate (affineVertices f).card j = i := ρ.apply_symm_apply i
    simpa only [r, E, ρ, n, euclideanRadial, euclideanTangentSide,
      hMove, show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_smul,
      one_smul, zero_add] using h)
  have hRO : 0 < (E i / r i).im := div_im_pos_of_cross_pos hR (by
    have h := orderedAffineVertex_radial_tangent_cross_pos f hK c hc i (0 : I)
    simpa only [r, E, ρ, n, euclideanRadial, euclideanTangentSide, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero] using h)
  have hRatio := principalComplexHalfAngle_div_of_im_pos hRO hRI
  have hEq : (E i / r i) / (E j / r i) = E i / E j := by field_simp [hR, hE j]
  rw [hEq] at hRatio
  have hOut : principalComplexHalfAngle (E i / r i) =
      principalComplexHalfAngle (E i / E j) * principalComplexHalfAngle (E j / r i) := by
    rw [hRatio, div_mul_cancel]
  have hQuarter : principalComplexHalfAngle (-E j / E i) * principalComplexHalfAngle (E i / E j) =
      Circle.exp (Real.pi / 2) := by
    have h := principalComplexHalfAngle_neg_inv_mul hZ
    rwa [inv_div, ← neg_div] at h
  change (principalComplexHalfAngle (r i) * principalComplexHalfAngle (E j / r i)) * Circle.exp (Real.pi / 2) =
    (principalComplexHalfAngle (r i) * principalComplexHalfAngle (E i / r i)) * principalComplexHalfAngle (-E j / E i)
  rw [hOut, ← hQuarter]
  ac_rfl

#print axioms nativeEuclideanSideHalfSign_product
#print axioms nativeEuclideanIncomingHalf_mul_quarter

end WP.V5.Stage1.CoherentLift

/-! Half-angle endpoint signs of the physical upper-plane sides of the
same cyclic Klein polygon. Their product is computed through the actual
inverse-Klein tangent homotopy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 950000
open Set Topology
open scoped UpperHalfPlane unitInterval BigOperators

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.FiniteHalfspaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.PlanarFaces WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

private theorem quarterCircle_sq : Circle.exp (Real.pi / 2) ^ 2 = -(1 : Circle) := by
  rw [pow_two, ← Circle.exp_add, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
  apply Subtype.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hK : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))

include hK in
/-- The actual upper-plane side tangents admit compatible roots whose
relative incoming endpoint signs multiply to `-1` around the boundary.
The incoming root is measured with the interior corner's positive half-angle. -/
theorem exists_nativeKleinPhysicalHalfSign_product
    (z : Fin (affineVertices f).card → ℍ) (hz : ∀ i, klein (z i) = orderedAffineVertex f c hc i) :
    let ρ := finRotate (affineVertices f).card
    let E := euclideanTangentSide f c hc
    ∃ U : Fin (affineVertices f).card → Circle, ∃ H : Fin (affineVertices f).card → C(I, Circle),
      (∀ i, H i 0 = U i) ∧
      (∀ i t, ((H i t : Circle) : ℂ)^2 = realMobiusUnitDirection
        (closedKleinTangentMap (kleinSegment (z i) (z (ρ i)) t) (E i))) ∧
      (∏ i, (H i 1 : ℂ) /
        (((U (ρ i) * principalComplexHalfAngle
          (-closedKleinTangentMap (z (ρ i)) (E i) / closedKleinTangentMap (z (ρ i)) (E (ρ i)))) /
            Circle.exp (Real.pi / 2) : Circle) : ℂ)) = -1 := by
  classical
  let n := (affineVertices f).card
  let ρ := finRotate n
  let p := orderedAffineVertex f c hc
  let E := euclideanTangentSide f c hc
  have hE (i : Fin n) : E i ≠ 0 := sub_ne_zero.mpr (orderedAffineVertex_adjacent_ne f hK c hc i).symm
  have hzNe (i : Fin n) : z i ≠ z (ρ i) := fun h =>
    orderedAffineVertex_adjacent_ne f hK c hc i ((hz i).symm.trans ((congrArg klein h).trans (hz (ρ i))))
  let P (i : Fin n) := nativeKleinSideTangentPhase (z i) (z (ρ i)) (hzNe i)
  let out (i : Fin n) (s : I) := nativeKleinTangentHomotopy s (z i) (E i)
  let inc (i : Fin n) (s : I) := nativeKleinTangentHomotopy s (z i) (E (ρ.symm i))
  have hOut (i : Fin n) (s : I) : out i s ≠ 0 := nativeKleinTangentHomotopy_ne_zero s (z i) (hE i)
  have hIn (i : Fin n) (s : I) : inc i s ≠ 0 := nativeKleinTangentHomotopy_ne_zero s (z i) (hE (ρ.symm i))
  let tangentInput (i j : Fin n) (s : I) : I × ℍ × ℂ := (s, z i, E j)
  have hInput (i j : Fin n) : Continuous (tangentInput i j) :=
    (continuous_id : Continuous (fun s : I => s)).prodMk
      (continuous_const : Continuous (fun _ : I => (z i, E j)))
  have hOutC (i : Fin n) : Continuous (out i) :=
    continuous_nativeKleinTangentHomotopy.comp (hInput i i)
  have hInC (i : Fin n) : Continuous (inc i) :=
    continuous_nativeKleinTangentHomotopy.comp (hInput i (ρ.symm i))
  have hChord (i : Fin n) : klein (z (ρ i)) - klein (z i) = E i := by
    rw [hz, hz]
    rfl
  have hStart (i : Fin n) (s : I) : P i (s, 0) = normalizedComplexCircle (out i s) (hOut i s) := by
    apply Circle.ext
    change realMobiusUnitDirection
      (nativeKleinTangentHomotopy s (kleinSegment (z i) (z (ρ i)) 0) (klein (z (ρ i)) - klein (z i))) =
        realMobiusUnitDirection (nativeKleinTangentHomotopy s (z i) (E i))
    exact congrArg realMobiusUnitDirection
      (congrArg₂ (nativeKleinTangentHomotopy s) (kleinSegment_zero (z i) (z (ρ i))) (hChord i))
  have hEnd (i : Fin n) (s : I) : P i (s, 1) = normalizedComplexCircle (inc (ρ i) s) (hIn (ρ i) s) := by
    apply Circle.ext
    change realMobiusUnitDirection
      (nativeKleinTangentHomotopy s (kleinSegment (z i) (z (ρ i)) 1) (klein (z (ρ i)) - klein (z i))) =
        realMobiusUnitDirection (nativeKleinTangentHomotopy s (z (ρ i)) (E (ρ.symm (ρ i))))
    have hEdge : E i = E (ρ.symm (ρ i)) := congrArg E (ρ.symm_apply_apply i).symm
    exact congrArg realMobiusUnitDirection
      (congrArg₂ (nativeKleinTangentHomotopy s) (kleinSegment_one (z i) (z (ρ i))) ((hChord i).trans hEdge))
  let startPath (i : Fin n) := (P i).comp ⟨fun s => (s, (0 : I)), continuous_id.prodMk continuous_const⟩
  have hStartSquare (i : Fin n) : (nativeEuclideanOutgoingHalf f c hc i)^2 = startPath i 0 := by
    rw [nativeEuclideanOutgoingHalf_sq f hK c hc]
    apply Subtype.ext
    change realMobiusUnitDirection (E i) = (P i (0, 0) : ℂ)
    rw [nativeKleinSideTangentPhase_zero, hz, hz]
    rfl
  choose startRoot hStartEu hStartRoot using fun i =>
    exists_circle_half_angle (startPath i) (nativeEuclideanOutgoingHalf f c hc i) (hStartSquare i)
  let corner (i : Fin n) (s : I) := -inc i s / out i s
  have hCornerIm (i : Fin n) (s : I) : 0 < (corner i s).im := by
    let j := ρ.symm i
    have hj : j ≠ i ∧ j ≠ ρ i := by
      have hAux (N : ℕ) (hN : 3 ≤ N) (k : Fin N) :
          (finRotate N).symm k ≠ k ∧ (finRotate N).symm k ≠ finRotate N k := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN
        have hN' : N = m + 3 := by omega
        clear hm
        subst N
        exact centerMap_rotate_prev_distinct k
      exact hAux n (three_le_affineVertices f hK c hc) i
    have hc' := orderedAffineVertex_strictConvexCycle f hK c hc i j hj.1 hj.2
    have hGeom : 0 < cross (E i) (-E j) := by
      change 0 < cross (p (ρ i) - p i) (-(p (ρ j) - p j))
      rw [ρ.apply_symm_apply, neg_sub]
      exact hc'
    have hPos := nativeKleinTangentHomotopy_det_pos s (z i) hGeom
    rw [nativeKleinTangentHomotopy_neg] at hPos
    change 0 < cross (out i s) (-inc i s) at hPos
    change 0 < (-inc i s / out i s).im
    rw [Complex.div_im, ← sub_div, mul_comm (-inc i s).im (out i s).re,
      mul_comm (-inc i s).re (out i s).im]
    exact div_pos hPos (Complex.normSq_pos.mpr (hOut i s))
  have hCornerC (i : Fin n) : Continuous (corner i) := (hInC i).neg.div (hOutC i) (hOut i)
  let ref (i : Fin n) : C(I, Circle) :=
    ⟨fun s => (startRoot i s * principalComplexHalfAngle (corner i s)) / Circle.exp (Real.pi/2),
      ((startRoot i).continuous.mul (continuousOn_principalComplexHalfAngle.comp_continuous (hCornerC i)
        (fun s => Complex.mem_slitPlane_iff.mpr (Or.inr (hCornerIm i s).ne')))).div_const _⟩
  have hRef (i : Fin n) (s : I) : (ref (ρ i) s)^2 = P i (s, 1) := by
    let j := ρ i
    have hNZ : corner j s ≠ 0 := fun h => (hCornerIm j s).ne' (by simp [h])
    have he := hStartRoot j s
    change (startRoot j s)^2 = P j (s, 0) at he
    change ((startRoot j s * principalComplexHalfAngle (corner j s)) / Circle.exp (Real.pi/2))^2 = _
    rw [div_pow, mul_pow, he, hStart, principalComplexHalfAngle_sq hNZ, quarterCircle_sq, hEnd]
    apply Subtype.ext
    change (realMobiusUnitDirection (out j s) * realMobiusUnitDirection (corner j s)) / (-1) =
      realMobiusUnitDirection (inc j s)
    rw [← realMobiusUnitDirection_mul]
    have hmul : out j s * corner j s = -inc j s := by
      change out j s * (-inc j s / out j s) = _
      rw [mul_comm, div_mul_cancel₀ _ (hOut j s)]
    rw [hmul, realMobiusUnitDirection_neg]
    simp
  have hReferenceEu (i : Fin n) : ref i 0 = nativeEuclideanIncomingHalf f c hc i := by
    change (startRoot i 0 * principalComplexHalfAngle (-inc i 0 / out i 0)) / Circle.exp (Real.pi/2) = _
    rw [hStartEu i, show inc i 0 = E (ρ.symm i) from nativeKleinTangentHomotopy_zero _ _,
      show out i 0 = E i from nativeKleinTangentHomotopy_zero _ _, ← nativeEuclideanIncomingHalf_mul_quarter f hK c hc i,
      mul_div_cancel_right]
  choose transport hTransStart hTransSq hTransSign using fun i =>
    circle_half_angle_path_homotopy (P i) (startRoot i) (ref (ρ i)) (hStartRoot i) (hRef i)
  let H (i : Fin n) : C(I, Circle) := (transport i).comp ⟨fun t => ((1 : I), t), continuous_const.prodMk continuous_id⟩
  refine ⟨fun i => startRoot i 1, H, fun i => hTransStart i 1, ?_, ?_⟩
  · intro i t
    have h := congrArg (fun x : Circle => (x : ℂ)) (hTransSq i (1, t))
    rw [Circle.coe_pow] at h
    change ((H i t : Circle) : ℂ)^2 = _ at h
    have hPhys : (P i (1, t) : ℂ) = realMobiusUnitDirection
        (closedKleinTangentMap (kleinSegment (z i) (z (ρ i)) t) (E i)) := by
      change realMobiusUnitDirection (nativeKleinTangentHomotopy 1 _ (klein (z (ρ i)) - klein (z i))) = _
      rw [nativeKleinTangentHomotopy_one, hz, hz]
      rfl
    exact h.trans hPhys
  · have hConst (i : Fin n) (t : I) : transport i (0, t) = nativeEuclideanOutgoingHalf f c hc i := by
      let route : C(I, Circle) := (transport i).comp ⟨fun t => ((0 : I), t), continuous_const.prodMk continuous_id⟩
      let C := ContinuousMap.const I (nativeEuclideanOutgoingHalf f c hc i)
      have he : route = C := circle_half_angle_unique route C ((hTransStart i 0).trans (hStartEu i)) (by
        intro q
        change (transport i (0, q))^2 = (nativeEuclideanOutgoingHalf f c hc i)^2
        rw [hTransSq i, nativeEuclideanOutgoingHalf_sq f hK c hc]
        apply Circle.ext
        change (P i (0, q) : ℂ) = realMobiusUnitDirection (E i)
        exact (nativeKleinSideTangentPhase_zero _ _ _ _).trans (congrArg realMobiusUnitDirection (hChord i)))
      exact congrArg (fun a : C(I, Circle) => a t) he
    have hFactor (i : Fin n) : ((H i 1 : Circle) : ℂ) / (ref (ρ i) 1 : ℂ) =
        (nativeEuclideanOutgoingHalf f c hc i : ℂ) / (nativeEuclideanIncomingHalf f c hc (ρ i) : ℂ) := by
      have h := hTransSign i 1
      rwa [hConst i 1, hReferenceEu (ρ i)] at h
    have hRefPhys (i : Fin n) : ref (ρ i) 1 =
        (startRoot (ρ i) 1 * principalComplexHalfAngle
          (-closedKleinTangentMap (z (ρ i)) (E i) / closedKleinTangentMap (z (ρ i)) (E (ρ i)))) /
            Circle.exp (Real.pi/2) := by
      change (startRoot (ρ i) 1 * principalComplexHalfAngle (-inc (ρ i) 1 / out (ρ i) 1)) / _ = _
      simp only [inc, out, nativeKleinTangentHomotopy_one, ρ.symm_apply_apply]
    calc
      _ = ∏ i, (H i 1 : ℂ) / (ref (ρ i) 1 : ℂ) := by
        apply Finset.prod_congr rfl
        intro i _
        exact congrArg (fun u : Circle => (H i 1 : ℂ) / (u : ℂ)) (hRefPhys i).symm
      _ = ∏ i, (nativeEuclideanOutgoingHalf f c hc i : ℂ) /
          (nativeEuclideanIncomingHalf f c hc (ρ i) : ℂ) :=
        Finset.prod_congr rfl (fun i _ => hFactor i)
      _ = -1 := nativeEuclideanSideHalfSign_product f hK c hc

#print axioms exists_nativeKleinPhysicalHalfSign_product

end WP.V5.Stage1.CoherentLift

/-! The original compact Dirichlet boundary supplies actual square roots
for the paired-side signs and the genuine Poincaré corner angle factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Topology
open scoped UpperHalfPlane MatrixGroups unitInterval BigOperators

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : Subgroup PSL2} [DiscreteTopology Γ] (hTF : TorsionFree Γ)
variable (F : Finset Γ)
variable (hModel : klein '' nativeClosedDirichlet Γ = affineRegion (nativeComparisonFamily F))
variable (hCompact : IsCompact (affineRegion (nativeComparisonFamily F)))
variable (hCenter : klein UpperHalfPlane.I ∈ interior (affineRegion (nativeComparisonFamily F)))

local notation "N" => Finset.card (affineVertices (nativeComparisonFamily F))
local notation "v" => nativeDirichletVertex F hModel hCenter
local notation "a" => nativeDirichletCyclicLabel F hCompact hCenter
local notation "τ" => nativeDirichletCyclicPairing hTF F hModel hCompact hCenter
local notation "ν" => nativeDirichletVertexCycle hTF F hModel hCompact hCenter
local notation "ρ" => finRotate N

private theorem quarter_circle_coe : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- The actual half-angle choices yield the full set of signs. Each pair
uses the literal inverse lift, and the endpoint products are those of the
one original physical Dirichlet boundary. -/
theorem exists_nativeDirichlet_physical_corner_signs
    (L : Fin N → SL(2, ℝ)) (hL : ∀ i, (QuotientGroup.mk (L i) : PSL2) = ((a i)⁻¹ : Γ).val)
    (hInv : ∀ i, L (τ i) = (L i)⁻¹) :
    ∃ U s ε : Fin N → ℂ,
      (∀ i, U i ≠ 0) ∧ (∀ i, (s i)^2 = 1) ∧ (∀ i, (ε i)^2 = 1) ∧
      (∀ i, s i * s (τ i) = -(ε i * ε (τ i))) ∧ (∏ i, ε i) = -1 ∧
      (∀ i, realMobiusHalfPhase (L i) (v i) * U i = s i *
        Complex.exp ((↑(poincarePolygonAngle v (ν i) / 2) : ℂ) * Complex.I) * U (ν i)) := by
  let f := nativeComparisonFamily F
  let c := klein UpperHalfPlane.I
  have hz (i : Fin N) : klein (v i) = orderedAffineVertex f c hCenter i :=
    (nativeDirichletVertex_spec F hModel hCenter i).2
  let e (i : Fin N) := klein (v (ρ i)) - klein (v i)
  have he (i : Fin N) : euclideanTangentSide f c hCenter i = e i := by
    change orderedAffineVertex f c hCenter (ρ i) - orderedAffineVertex f c hCenter i = e i
    rw [← hz, ← hz]
  obtain ⟨Uc,H,hStart,hCircle,hProd⟩ :=
    exists_nativeKleinPhysicalHalfSign_product f hCompact c hCenter v hz
  simp only [he] at hCircle hProd
  let U (i : Fin N) : ℂ := Uc i
  let out (i : Fin N) := closedKleinTangentMap (v i) (e i)
  let inc (i : Fin N) := closedKleinTangentMap (v i) (e ((Equiv.symm ρ) i))
  have hOut (i : Fin N) : out i ≠ 0 := by
    have hi : e i ≠ 0 := sub_ne_zero.mpr (by
      rw [hz, hz]
      exact (orderedAffineVertex_adjacent_ne f hCompact c hCenter i).symm)
    intro h
    apply hi
    apply closedKleinTangentMap_injective (v i)
    rw [map_zero]
    exact h
  have hIn (i : Fin N) : inc i ≠ 0 := by
    have hi : e ((Equiv.symm ρ) i) ≠ 0 := sub_ne_zero.mpr (by
      rw [hz, hz]
      exact (orderedAffineVertex_adjacent_ne f hCompact c hCenter ((Equiv.symm ρ) i)).symm)
    intro h
    apply hi
    apply closedKleinTangentMap_injective (v i)
    rw [map_zero]
    exact h
  have hCircleZero (i : Fin N) : (U i)^2 = realMobiusUnitDirection (out i) := by
    have hAtStart := congrArg (fun z : Circle => (z : ℂ)^2) (hStart i)
    have hPhase := congrArg (fun z : ℍ => realMobiusUnitDirection (closedKleinTangentMap z (e i)))
      (kleinSegment_zero (v i) (v (ρ i)))
    exact hAtStart.symm.trans ((hCircle i 0).trans hPhase)
  have hCircleOne (i : Fin N) : (H i 1 : ℂ)^2 =
      realMobiusUnitDirection (closedKleinTangentMap (v (ρ i)) (e i)) := by
    have hPhase := congrArg (fun z : ℍ => realMobiusUnitDirection (closedKleinTangentMap z (e i)))
      (kleinSegment_one (v i) (v (ρ i)))
    exact (hCircle i 1).trans hPhase
  let Bc (i : Fin N) : Circle := Uc i * principalComplexHalfAngle (-inc i / out i)
  let B (i : Fin N) : ℂ := Bc i
  have hU (i : Fin N) : U i ≠ 0 := Circle.coe_ne_zero _
  have hB (i : Fin N) : B i ≠ 0 := Circle.coe_ne_zero _
  have hBsq (i : Fin N) : (B i)^2 = -realMobiusUnitDirection (inc i) := by
    have ht := congrArg (fun z : Circle => (z : ℂ))
      (principalComplexHalfAngle_sq (div_ne_zero (neg_ne_zero.mpr (hIn i)) (hOut i)))
    simp only [Circle.coe_pow] at ht
    change (U i * (principalComplexHalfAngle (-inc i / out i) : ℂ))^2 = _
    rw [mul_pow,ht,hCircleZero]
    change realMobiusUnitDirection (out i) * realMobiusUnitDirection (-inc i / out i) = _
    rw [← realMobiusUnitDirection_mul, mul_comm (out i), div_mul_cancel₀ _ (hOut i), realMobiusUnitDirection_neg]
  let ε (i : Fin N) : ℂ := (H i 1 : ℂ) / (B (ρ i) / Complex.I)
  let s (i : Fin N) := realMobiusHalfPhase (L i) (v i) * U i / B (ν i)
  have hEnd (i : Fin N) : (H i 1 : ℂ) = ε i * (B (ρ i) / Complex.I) :=
    (div_mul_cancel₀ _ (div_ne_zero (hB (ρ i)) Complex.I_ne_zero)).symm
  have hCorner (i : Fin N) : realMobiusHalfPhase (L i) (v i) * U i = s i * B (ν i) :=
    (div_mul_cancel₀ _ (hB (ν i))).symm
  have hε (i : Fin N) : (ε i)^2 = 1 := by
    have hRef : (B (ρ i) / Complex.I)^2 = (H i 1 : ℂ)^2 := by
      rw [div_pow, hBsq, Complex.I_sq, hCircleOne]
      simp only [neg_div,div_neg,div_one,neg_neg]
      change realMobiusUnitDirection (closedKleinTangentMap (v (ρ i)) (e ((Equiv.symm ρ) (ρ i)))) = _
      rw [Equiv.symm_apply_apply]
    change ((H i 1 : ℂ) / (B (ρ i) / Complex.I)) ^ 2 = 1
    rw [div_pow,hRef,div_self (pow_ne_zero 2 (Circle.coe_ne_zero _))]
  have hs (i : Fin N) : (s i)^2 = 1 := by
    have hAct (z : ℍ) : L i • z = (a i)⁻¹ • z := by
      change L i • z = (((a i)⁻¹ : Γ) : PSL2) • z
      rw [← hL i, mk_smul]
    obtain ⟨hA,hB'⟩ := nativeDirichletCyclic_endpoints_reverse hTF F hModel hCompact hCenter i
    have hmove : L i • v i = v (ν i) := (hAct _).trans hA
    have h' := native_reversedKleinChord_tangent_phase (L i) (v i) (v (ρ i))
      (v (τ i)) (v (ν i)) hmove ((hAct _).trans hB') (0 : I)
    change realMobiusHalfPhase (L i) (kleinSegment (v i) (v (ρ i)) 0)^2 *
      realMobiusUnitDirection (closedKleinTangentMap (kleinSegment (v i) (v (ρ i)) 0) (e i)) =
      -realMobiusUnitDirection (closedKleinTangentMap (L i • kleinSegment (v i) (v (ρ i)) 0) (e (τ i))) at h'
    have hseg : kleinSegment (v i) (v (ρ i)) (0 : I) = v i := kleinSegment_zero (v i) (v (ρ i))
    have hAtLeft := congrArg (fun z : ℍ => realMobiusHalfPhase (L i) z ^ 2 *
      realMobiusUnitDirection (closedKleinTangentMap z (e i))) hseg
    have hAtRight := congrArg (fun z : ℍ => -realMobiusUnitDirection (closedKleinTangentMap z (e (τ i))))
      ((congrArg (fun z : ℍ => L i • z) hseg).trans hmove)
    have hPhase : realMobiusHalfPhase (L i) (v i) ^ 2 * realMobiusUnitDirection (out i) =
        -realMobiusUnitDirection (closedKleinTangentMap (v (ν i)) (e (τ i))) :=
      hAtLeft.symm.trans (h'.trans hAtRight)
    have hIncoming : inc (ν i) = closedKleinTangentMap (v (ν i)) (e (τ i)) := by
      change closedKleinTangentMap (v (ν i)) (e ((Equiv.symm ρ) (ρ (τ i)))) = _
      rw [Equiv.symm_apply_apply]
    change (realMobiusHalfPhase (L i) (v i) * U i / B (ν i))^2 = 1
    rw [div_pow,mul_pow,hCircleZero,hPhase,hBsq,hIncoming,div_self (by
      rw [← hIncoming, ← hBsq]; exact pow_ne_zero 2 (hB (ν i)))]
  have hProd' : (∏ i, ε i) = -1 := by
    have hSame (i : Fin N) : ε i = (H i 1 : ℂ) /
        (((Uc (ρ i) * principalComplexHalfAngle
          (-closedKleinTangentMap (v (ρ i)) (e i) / closedKleinTangentMap (v (ρ i)) (e (ρ i)))) /
          Circle.exp (Real.pi / 2) : Circle) : ℂ) := by
      change (H i 1 : ℂ) / (B (ρ i) / Complex.I) = _
      dsimp only [B,Bc,inc,out]
      rw [Equiv.symm_apply_apply,Circle.coe_div,quarter_circle_coe]
    simpa only [hSame] using hProd
  have hArg (i : Fin N) : (-inc i / out i).arg = poincarePolygonAngle v i := by
    have hInRev : -inc i = closedKleinTangentMap (v i) (klein (v ((Equiv.symm ρ) i)) - klein (v i)) := by
      rw [show inc i = closedKleinTangentMap (v i) (e ((Equiv.symm ρ) i)) from rfl, ← map_neg]
      simp only [e, Equiv.apply_symm_apply, neg_sub]
    rw [hInRev]
    exact nativeDirichlet_corner_arg_eq_poincare_angle F hModel hCompact hCenter i
  have hExp (i : Fin N) : B i = Complex.exp ((↑(poincarePolygonAngle v i / 2) : ℂ) * Complex.I) * U i := by
    change (↑(Uc i * principalComplexHalfAngle (-inc i / out i)) : ℂ) = _
    rw [Circle.coe_mul, principalComplexHalfAngle,Circle.coe_exp,hArg,mul_comm]
  refine ⟨U,s,ε,hU,hs,hε,?_,hProd',?_⟩
  · intro i
    exact nativeDirichlet_paired_half_signs hTF F hModel hCompact hCenter L hL hInv
      U B s ε hB (fun j => div_ne_zero (Circle.coe_ne_zero _) (div_ne_zero (hB (ρ j)) Complex.I_ne_zero))
      hs H (fun j => congrArg (fun z : Circle => (z : ℂ)) (hStart j)) hEnd hCircle hCorner i
  · intro i
    rw [hCorner i,hExp,mul_assoc]

#print axioms exists_nativeDirichlet_physical_corner_signs

end WP.V5.Stage1.CoherentLift
