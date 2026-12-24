import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
import Papers.WP.Proof.Geometry.CoherentSL.Source
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

/-! The actual periodized Abel kernel in Huang (5.17). The diagonal uses
the same physical deck group and the same original radial integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

namespace WP.V5.AmbientSpectral

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Spectral.DetectorProof
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The literal native periodization on the coherent cover. -/
def periodizedAbelKernel (Γ : Subgroup SL(2,ℝ)) (f : ℝ → ℝ) (z w : ℍ) : ℝ :=
  ∑' γ : Γ, radialKernel f (dist z ((γ : SL(2,ℝ)) • w))

/-- The native kernel is invariant under independent changes of each lift.
The reindexing is the regular left and right group action, even before
imposing smoothness or support on the Abel test. -/
theorem periodizedAbelKernel_change_lifts (Γ : Subgroup SL(2,ℝ))
    (f : ℝ → ℝ) (z w : ℍ) (a b : Γ) :
    periodizedAbelKernel Γ f (a • z) (b • w) = periodizedAbelKernel Γ f z w := by
  let e := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
  unfold periodizedAbelKernel
  rw [← e.tsum_eq]
  apply tsum_congr
  intro c
  congr 1
  change dist ((a : SL(2,ℝ)) • z)
      (((a*c*b⁻¹ : Γ):SL(2,ℝ)) • ((b : SL(2,ℝ)) • w)) = dist z ((c : SL(2,ℝ)) • w)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,
    (isometry_smul ℍ (a : SL(2,ℝ))).dist_eq]

/-- The original Abel periodization as a two-variable function on the
physical SL quotient. -/
def orbitAbelKernel (Γ : Subgroup SL(2,ℝ)) (f : ℝ → ℝ) (p q : OrbitSurface Γ) : ℝ :=
  Quotient.liftOn₂ p q (periodizedAbelKernel Γ f) fun z w z' w' hz hw => by
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp (Quotient.sound hz)
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ w w').mp (Quotient.sound hw)
    rw [← ha, ← hb, periodizedAbelKernel_change_lifts]

theorem orbitAbelKernel_projection (Γ : Subgroup SL(2,ℝ)) (f : ℝ → ℝ) (z w : ℍ) :
    orbitAbelKernel Γ f (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ w) =
      periodizedAbelKernel Γ f z w := rfl

/-- The chosen source lift and every lift of the same physical point give
the identical native diagonal term, with no extra factor from the SL lift. -/
theorem diagonalKernel_eq_native_periodization (S : QuotientSurface.{u})
    (hc : S.domain = univ) (l : SL2Lift (sourceDeck S))
    (f : ℝ → ℝ) (z : ℍ) :
    diagonalKernel S f (S.project z) = periodizedAbelKernel l.group f z z := by
  let w := quotientLift S (S.project z)
  have hw : S.project w = S.project z := (Classical.choose_spec (S.surjective_on_domain (S.project z))).2
  obtain ⟨a,ha⟩ := (source_lift_projection_eq_iff S hc l z w).mp hw.symm
  calc
    _ = periodizedAbelKernel l.group f w w := by
      change (∑' γ : S.Γ, radialKernel f (dist w (γ.val w))) = _
      rw [← (sourceDeckLiftEquiv S l).toEquiv.tsum_eq]
      unfold periodizedAbelKernel
      apply tsum_congr
      intro b
      rw [show ((sourceDeckLiftEquiv S l).toEquiv b).val w =
        (b : SL(2,ℝ)) • w from sourceDeckLiftEquiv_action S l b w]
    _ = _ := by
      change a • z = w at ha
      rw [← ha,periodizedAbelKernel_change_lifts]

/-- The coherent SL lift has Bruin's integration divisor one. -/
theorem coherent_source_lift_neg_one_not_mem (S : QuotientSurface.{u})
    (l : SL2Lift (sourceDeck S)) : (-1 : SL(2,ℝ)) ∉ l.group := by
  intro h
  let : IsCancelSMul l.group ℍ := source_lift_free S l
  let a : l.group := ⟨-1,h⟩
  have hFix : a • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (-1 : SL(2,ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [WP.Geometry.HyperbolicModel.Axial.neg_smul,one_smul]
  have hOne : a = 1 := IsCancelSMul.eq_one_of_smul hFix
  have hEntry := congrArg (fun b : l.group => ((b : SL(2,ℝ)) 0 0)) hOne
  change (-1 : SL(2,ℝ)) 0 0 = (1 : SL(2,ℝ)) 0 0 at hEntry
  norm_num at hEntry

/-- The inverse Abel kernel vanishes beyond the original support radius.
Every differentiated test still vanishes on that open tail. -/
theorem radialKernel_zero_outside (f : ℝ → ℝ) (T : ℝ)
    (hf : ∀ u > T, f u = 0) {ρ : ℝ} (hρ : T ≤ ρ) :
    radialKernel f ρ = 0 := by
  unfold radialKernel
  have hDeriv (u : ℝ) (hu : ρ < u) : deriv f u = 0 := by
    have hEq : f =ᶠ[𝓝 u] fun _ => (0:ℝ) :=
      mem_of_superset (Ioi_mem_nhds (hρ.trans_lt hu)) (fun x hx => hf x hx)
    rw [hEq.deriv_eq,deriv_const]
  have hInt : (∫ u in Ioi ρ, deriv f u / Real.sqrt (Real.cosh u - Real.cosh ρ)) = 0 := by
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hDeriv u hu,zero_div]
  rw [hInt,mul_zero]

/-- The local finiteness at a pair of lifts used in the absolute pretrace
expansion. It is uniform on a product of metric neighborhoods. -/
theorem periodizedAbelKernel_local_finite (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (f : ℝ → ℝ) (T : ℝ) (hf : ∀ u > T, f u = 0) (z w : ℍ) :
    ∃ s : Finset Γ, ∀ z' ∈ ball z 1, ∀ w' ∈ ball w 1,
      periodizedAbelKernel Γ f z' w' =
        ∑ γ ∈ s, radialKernel f (dist z' ((γ : SL(2,ℝ)) • w')) := by
  classical
  let s := (finite_bounded_deck_displacement Γ z (T+dist w z+2)).toFinset
  refine ⟨s,?_⟩
  intro z' hz' w' hw'
  unfold periodizedAbelKernel
  apply tsum_eq_sum
  intro γ hγ
  apply radialKernel_zero_outside f T hf
  have hOut : T+dist w z+2 < dist z ((γ : SL(2,ℝ)) • z) :=
    lt_of_not_ge fun h => hγ (Set.Finite.mem_toFinset _ |>.mpr h)
  have hz : dist z z' < 1 := by simpa only [mem_ball,dist_comm] using hz'
  have hw : dist w' w < 1 := hw'
  have hTri : dist z ((γ : SL(2,ℝ)) • z) ≤
      dist z z' + dist z' ((γ : SL(2,ℝ)) • w') + dist w' z := by
    calc
      _ ≤ dist z z' + dist z' ((γ : SL(2,ℝ)) • z) := dist_triangle _ _ _
      _ ≤ dist z z' + (dist z' ((γ : SL(2,ℝ)) • w') +
          dist ((γ : SL(2,ℝ)) • w') ((γ : SL(2,ℝ)) • z)) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ = _ := by rw [(isometry_smul ℍ (γ : SL(2,ℝ))).dist_eq]; ring
  linarith only [hOut,hz,hw,hTri,dist_triangle w' w z]

end WP.V5.AmbientSpectral
