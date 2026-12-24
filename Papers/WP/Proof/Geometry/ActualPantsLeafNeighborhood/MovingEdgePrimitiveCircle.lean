import Papers.WP.Proof.Geometry.HyperbolicWholeLoopLift
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant
import Papers.WP.Proof.Topology.Annulus.CirclePrimitive

/-! A primitive ambient waist carried by a circle determines the same
unoriented class as one traverse of that circle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Topology.PeriodicPathLift WP.Topology.SimpleLoopPrimitive
open WP.External.ShortLoopStraighteningGeometry
open scoped UpperHalfPlane MatrixGroups

local notation "C₁" => AddCircle (1:ℝ)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem same_starting_lift_same_endpoint (f : ClosedLoop (OrbitSurface Γ))
    (H L : C(unitInterval,ℍ))
    (hH : OrbitSurface.projection Γ ∘ H = f.map) (hL : OrbitSurface.projection Γ ∘ L = f.map)
    (he : L 0 = H 0) (γ δ : Γ)
    (hγ : H 1 = γ • H 0) (hδ : L 1 = δ • H 0) :
    δ = γ := by
  let cov := OrbitSurface.projection_isCoveringMap Γ
  have hStart : f.map 0 = OrbitSurface.projection Γ (H 0) := (congrFun hH 0).symm
  have hEq : (L : unitInterval → ℍ) = H :=
    ((cov.eq_liftPath_iff hStart).mpr ⟨L.continuous,hL,he⟩).trans
      ((cov.eq_liftPath_iff hStart).mpr ⟨H.continuous,hH,rfl⟩).symm
  have he₀ : L 1 = H 1 := congrFun hEq 1
  have he₁ : δ • H 0 = γ • H 0 := hδ.symm.trans (he₀.trans hγ)
  have hu : (γ⁻¹ * δ) • H 0 = H 0 := by rw [mul_smul,he₁,inv_smul_smul]
  have hCancel : γ⁻¹ * δ = 1 := IsCancelSMul.eq_one_of_smul hu
  calc
    δ = γ * (γ⁻¹ * δ) := (mul_inv_cancel_left γ δ).symm
    _ = γ := by rw [hCancel,mul_one]

/-- Replacing a primitive loop by a circle-valued parametrization preserves
the unoriented once-around geodesic class. The signed winding is shown to
be one or minus one from the original deck endpoint. -/
theorem moving_edge_primitive_through_circle
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (γ : Γ) (hγ : F 1 = (γ : SL(2,ℝ)) • F 0)
    (hprim : ∀ δ : Γ, ∀ m : ℕ, 2 ≤ m → δ^m ≠ γ)
    (P : C(C₁, OrbitSurface Γ)) (p : ClosedLoop C₁)
    (hFactor : f.FreelyHomotopic (mapLoop P p)) :
    f.UnorientedFreelyHomotopic (mapLoop P standardAddLoop) := by
  obtain ⟨H,hH,hHγ⟩ := exists_lift_of_freelyHomotopic Γ f (mapLoop P p) hFactor F hF γ hγ
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) (p.map 0)
  have hx' : p.map 0 = (x : C₁) := hx.symm
  let cover := unitCover.isCoveringMap
  let φ := cover.liftPath p.map x hx'
  have hφ : (fun t : ℝ => (t : C₁)) ∘ φ = p.map := cover.liftPath_lifts p.map x hx'
  have hφApp (t : unitInterval) : (φ t : C₁) = p.map t := congrFun hφ t
  have hφ₀ : φ 0 = x := cover.liftPath_zero p.map x hx'
  have hφEnd : ((φ 1 - x : ℝ) : C₁) = 0 := by
    rw [AddCircle.coe_sub,hφApp,←p.closed,hx',sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hφEnd
  have hφ₁ : φ 1 - x = (n : ℝ) := by
    simpa only [zsmul_eq_mul,mul_one] using hn.symm
  let p₀ : ℝ → C₁ := fun t => ((t+x : ℝ) : C₁)
  have hPer : Function.Periodic p₀ 1 := by
    intro t
    change ((t+1+x : ℝ) : C₁) = ((t+x : ℝ) : C₁)
    rw [add_right_comm t 1 x, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let g : ClosedLoop (OrbitSurface Γ) :=
    ⟨⟨fun t => P (p₀ t.val), P.continuous.comp
        ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_subtype_val.add continuous_const))⟩,
      congrArg P (show p₀ 0 = p₀ 1 from (zero_add (1:ℝ) ▸ hPer 0).symm)⟩
  have hg₀ : g.map 0 = OrbitSurface.projection Γ (H 0) := by
    refine Eq.trans ?_ (congrFun hH 0).symm
    change P ((0+x:ℝ) : C₁) = P (p.map 0)
    rw [zero_add,hx']
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let G := cov.liftPath g.map (H 0) hg₀
  have hG : OrbitSurface.projection Γ ∘ G = g.map := cov.liftPath_lifts g.map (H 0) hg₀
  have hG₀ : G 0 = H 0 := cov.liftPath_zero g.map (H 0) hg₀
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (G 0) (G 1)).mp
    ((congrFun hG 0).trans (g.closed.trans (congrFun hG 1).symm))
  have hG₁ : G 1 = (δ : SL(2,ℝ)) • G 0 := hδ.symm
  let L : C(unitInterval, ℍ) :=
    (wholeLift Γ G δ hG₁).comp ⟨fun t => φ t-x,φ.continuous.sub continuous_const⟩
  have hL₀ : L 0 = H 0 := by
    change wholeLift Γ G δ hG₁ (φ 0-x) = H 0
    rw [hφ₀,sub_self]
    exact (wholeLift_on_unit Γ G δ hG₁ 0).trans hG₀
  have hL₁ : L 1 = (δ ^ n : Γ) • H 0 := by
    change wholeLift Γ G δ hG₁ (φ 1-x) = _
    rw [hφ₁]
    have hp := periodicExtension_add_int (deckHomeomorph Γ δ) G hG₁ 0 n
    rw [zero_add,←map_zpow] at hp
    change wholeLift Γ G δ hG₁ n = (δ ^ n : Γ) • wholeLift Γ G δ hG₁ 0 at hp
    rw [hp]
    exact congrArg (fun z : ℍ => (δ ^ n : Γ) • z) ((wholeLift_on_unit Γ G δ hG₁ 0).trans hG₀)
  have hL : OrbitSurface.projection Γ ∘ L = (mapLoop P p).map := by
    funext t
    let r := φ t-x
    change OrbitSurface.projection Γ (wholeLift Γ G δ hG₁ r) = P (p.map t)
    have hProj := periodicExtension_projection (deckHomeomorph Γ δ) G hG₁
      (OrbitSurface.projection Γ) (OrbitSurface.projection_smul Γ δ) r
    change OrbitSurface.projection Γ (wholeLift Γ G δ hG₁ r) =
      OrbitSurface.projection Γ (G (fractionParameter r)) at hProj
    have hG' (s : unitInterval) : OrbitSurface.projection Γ (G s) = g.map s := congrFun hG s
    rw [hProj,hG']
    change P ((Int.fract r+x : ℝ) : C₁) = P (p.map t)
    have hz : ((↑(Int.floor r) : ℝ) : C₁) = 0 := by
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨Int.floor r,by rw [zsmul_eq_mul,mul_one]⟩
    have hr : Int.fract r+x = φ t-(Int.floor r : ℝ) := by
      change r-(Int.floor r : ℝ)+x = _
      calc
        _ = r+x-(Int.floor r : ℝ) := (add_sub_right_comm r x _).symm
        _ = _ := congrArg (fun y : ℝ => y-(Int.floor r : ℝ)) (sub_add_cancel (φ t) x)
    rw [hr,AddCircle.coe_sub,hz,sub_zero,hφApp]
  have hPow : δ^n = γ := by
    exact same_starting_lift_same_endpoint Γ (mapLoop P p) H L hH hL hL₀ γ (δ^n) hHγ hL₁
  have hN : n = 1 ∨ n = -1 := by
    cases n with
    | ofNat m =>
      have hm : δ^m = γ := (zpow_natCast δ m).symm.trans hPow
      by_cases hz : m = 0
      · exact (hprim 1 2 (by decide) (by simpa [hz] using hm)).elim
      by_cases h₁ : m = 1
      · exact Or.inl (by simp [h₁])
      exact (hprim δ m (by omega) hm).elim
    | negSucc m =>
      have hm : (δ⁻¹)^(m+1) = γ := by simpa only [zpow_negSucc,inv_pow] using hPow
      by_cases hz : m = 0
      · exact Or.inr (by simp [hz])
      exact (hprim δ⁻¹ (m+1) (by omega) hm).elim
  let q : C(unitInterval, C₁) :=
    ⟨fun t => (((n:ℝ)*t.val : ℝ) : C₁),
      (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val)⟩
  have hφend : φ 1 = φ 0 + n := by rw [hφ₀]; linarith
  have hloop : Nonempty (ContinuousMap.HomotopyWith (P.comp p.map) (P.comp q) (fun v => v 0 = v 1)) := by
    refine ⟨{
      toFun := fun t => P (((1-(t.1:ℝ))*φ t.2+(t.1:ℝ)*(n:ℝ)*(t.2:ℝ) : ℝ) : C₁)
      continuous_toFun := P.continuous.comp ((AddCircle.continuous_mk' (1:ℝ)).comp (by fun_prop))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      change P (((1-(0:ℝ))*φ t+0*(n:ℝ)*(t:ℝ) : ℝ) : C₁) = P (p.map t)
      simpa only [sub_zero,one_mul,zero_mul,add_zero] using congrArg P (hφApp t)
    · intro t
      change P (((1-(1:ℝ))*φ t+1*(n:ℝ)*(t:ℝ) : ℝ) : C₁) = P (q t)
      simp [q]
    · intro t
      have he : (1-(t:ℝ))*φ 1+(t:ℝ)*(n:ℝ)*1 =
          ((1-(t:ℝ))*φ 0+(t:ℝ)*(n:ℝ)*0) + (n:ℝ) := by rw [hφend]; ring
      have hz : ((↑n : ℝ) : C₁) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,mul_one]⟩
      change P (((1-(t:ℝ))*φ 0+(t:ℝ)*(n:ℝ)*0 : ℝ) : C₁) =
        P (((1-(t:ℝ))*φ 1+(t:ℝ)*(n:ℝ)*1 : ℝ) : C₁)
      rw [he]
      exact (congrArg P ((AddCircle.coe_add (1:ℝ) _ _).trans (by rw [hz,add_zero]))).symm
  obtain ⟨L⟩ := hloop
  obtain ⟨J⟩ := hFactor
  rcases hN with hn | hn
  · left
    have he : P.comp q = (mapLoop P standardAddLoop).map := by
      ext t
      change P ((((n:ℝ)*(t:ℝ)) : ℝ) : C₁) = P ((t:ℝ) : C₁)
      simp [hn]
    exact ⟨J.trans (he ▸ L)⟩
  · right
    have he : P.comp q = (mapLoop P standardAddLoop).reverse.map := by
      ext t
      change P ((((n:ℝ)*(t:ℝ)) : ℝ) : C₁) = P ((1-(t:ℝ) : ℝ) : C₁)
      rw [hn,Int.cast_neg,Int.cast_one,neg_one_mul,AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
      exact congrArg P (AddCircle.coe_neg _)
    exact ⟨J.trans (he ▸ L)⟩

end WP.V5.Stage1.LeafNeighborhood
