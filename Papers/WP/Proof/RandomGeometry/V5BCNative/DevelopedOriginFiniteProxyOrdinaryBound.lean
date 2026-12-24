import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginScaledProxyUpper
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSingleContourPeriod

/-! The already constructed joint Borel red clock gives the finite
upper bound at the actual nearest ordinary visit times. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set
open scoped unitInterval UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common CyclicReroot FirstCut WP.V5.Brownian.BC.Geometry WPQStarClassCoupling
open FiniteWPAreaLaw WP.V5.Brownian.TangentCoding

local instance ordinaryProxyLiftDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2

local instance ordinaryProxyLiftFree (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ :=
  WP.V5.Stage1.CoherentLift.classicalLift_free _ (finiteCofiniteGroup F t).val.property.2

theorem actual_finite_proxy_comm (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (t : StrictFiniteTree 0) (s u : I) :
    actualFiniteContourProxyDistance F n t s u = actualFiniteContourProxyDistance F n t u s := by
  unfold actualFiniteContourProxyDistance
  congr 1
  ext d
  change
    (∃ x ∈ actualFiniteContourHorocycle F n t s, ∃ y ∈ actualFiniteContourHorocycle F n t u, d = dist x y) ↔
    (∃ x ∈ actualFiniteContourHorocycle F n t u, ∃ y ∈ actualFiniteContourHorocycle F n t s, d = dist x y)
  constructor <;> rintro ⟨x,hx,y,hy,hD⟩ <;> exact ⟨y,hy,x,hx,hD.trans (dist_comm _ _)⟩

private theorem actual_finite_proxy_self (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (t : StrictFiniteTree 0) (s : I) : actualFiniteContourProxyDistance F n t s s = 0 := by
  let p := WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteStrictLift F t).group
    (actualFiniteContourLeaf n t s)
  let H := actualFiniteContourHorocycle F n t s
  let W : Set ℝ := {d | ∃ x ∈ H, ∃ y ∈ H, d = dist x y}
  have hp : p ∈ H := ⟨0,rfl⟩
  have hz : (0:ℝ) ∈ W := ⟨p,hp,p,hp,(dist_self p).symm⟩
  have hBdd : ∀ r ∈ W, 0 ≤ r := by rintro _ ⟨x,hx,y,hy,rfl⟩; exact dist_nonneg
  change sInf W = 0
  exact le_antisymm (csInf_le ⟨0,hBdd⟩ hz) (le_csInf ⟨0,hz⟩ hBdd)

private theorem finite_origin_circleLabelCost_comm (Z : ℝ → ℝ) (a b : I) :
    circleLabelCost 1 Z a b = circleLabelCost 1 Z b a := by
  unfold circleLabelCost
  rw [add_comm (Z a) (Z b),uIcc_comm,min_comm (a:ℝ),max_comm (a:ℝ)]

/-- Once the ordinary finite label signal is approximated uniformly,
the (67) upper bound applies on the same original proxy at all times.
Its right side reads the two exact nearest-leaf visits. -/
theorem actual_finite_ordinary_proxy_upper_at_nearest_leaves
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (Z : ℝ → ℝ) (hZ : Continuous Z) (δ : ℝ)
    (hδ : 0 ≤ δ) (s u : I) :
    let N := t.val.1.numLeaves
    let a := ((N:ℝ)+1)^(-(1/4:ℝ))
    let T := actualFiniteContourLeafTimes N t
    let i := nearestLeafIndex T s
    let j := nearestLeafIndex T u
    (∀ v : I, |a*actualOrdinaryContourLabelValue t v-Z v| ≤ δ) →
      a*actualFiniteContourProxyDistance F N t s u ≤
        circleLabelCost 1 Z (T i) (T j)/2+2*δ+a*(2*Real.log (N:ℝ)+10) := by
  intro N a T i j hApprox
  have hHor (r : I) : actualFiniteContourHorocycle F N t r =
      actualFiniteContourHorocycle F N t (T (nearestLeafIndex T r)) := by
    change actualFiniteContourHorocycle F N t r =
      actualFiniteContourHorocycle F N t (nearestLeafTime T r)
    unfold actualFiniteContourHorocycle
    rw [nearestLeafIndex_nearestLeafTime]
  have hProxy : actualFiniteContourProxyDistance F N t s u =
      actualFiniteContourProxyDistance F N t (T i) (T j) := by
    unfold actualFiniteContourProxyDistance
    rw [hHor s,hHor u]
  rw [hProxy]
  obtain ⟨f,_,hZero,_,hRows⟩ := original_finiteOrigin_indexed_directed_red_visits F
  let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
  have h₀ : x 0 = 0 := by
    change finiteOriginIndexedVisitPhase f t 0 = 0
    rw [finiteOriginIndexedVisitPhase_initial,hZero]
  obtain ⟨rows,hD⟩ := hRows t hN
  have hStrict (i j : Fin (N+1)) (h : T j < T i) :
      a*actualFiniteContourProxyDistance F N t (T i) (T j) ≤
        circleLabelCost 1 Z (T i) (T j)/2+2*δ+a*(2*Real.log (N:ℝ)+10) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      actual_finite_proxy_grid_scaled_upper_of_ordinary_label_approximation F t hN x
        (strictMono_liftContourAbscissas _) h₀ Z hZ δ i j h hD rows (by
          intro w
          simpa only [Nat.cast_add,Nat.cast_one] using hApprox w)
  rcases lt_trichotomy (T j) (T i) with h | h | h
  · exact hStrict i j h
  · rw [h,actual_finite_proxy_self,mul_zero]
    have hCost := circleLabelCost_nonneg 1 Z hZ (T i) (T i)
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hLog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    positivity
  · rw [actual_finite_proxy_comm F N t (T i) (T j),finite_origin_circleLabelCost_comm]
    exact hStrict j i h

end WP.V5.Brownian.BC
