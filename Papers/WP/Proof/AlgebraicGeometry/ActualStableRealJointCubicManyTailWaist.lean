import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailRound

/-! The second angular reading decays to every order on the same vertical waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

attribute [local instance] finiteType
open Sparse Sparse.Cubic.JointCap Physical.Weak Forget.Descent WP.External.TopPairing
variable {g n : ℕ} {hr : 2 < 2 * g + n} {t u : Fin n} {a b : ℝ}
local notation "h₂" => stable_succ hr
local notation "d₂" => WP.dimension g (n + 1)
local notation "V" => RealModel d₂
local notation "J₂" => Index (families h₂)
local notation "Y₂" => realDiagram (arrows hr)
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "J₀" => SmoothCurves.rotation d₂
variable (K : MeasuredCut hr t a) (L : MeasuredCut hr u b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y
variable {i j : Index (families (stable_succ hr))}
    {x : RealModel (WP.dimension g (n + 1))}

set_option maxHeartbeats 1900000 in
-- The inverse chart comparison and the waist estimate use the same lifted vector.
theorem many_waist (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (τ : Equiv.Perm (Fin (n + 1))) (h₀ : τ 0 ≠ 0) (h₁ : τ 0 ≠ t.succ)
    (hx : x ∈ (Y₂).chart i) (ε : ℝ) (N : ℕ) :
    ∃ δ C D F : ℝ, 0 < δ ∧ 0 < C ∧ 0 < D ∧ 0 < F ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr i →
        let m := K.otherMoment τ u i y
        m < δ → ∃ v : V, ‖collisionAngular hr t ε i y ![v]‖ ≤ C * m ^ N ∧
          ‖v‖ ≤ D * m ^ N ∧
          ∀ z, ((fderiv ℝ (K.otherMoment τ u i) y + capSlot (Ω₁ i y) v) z) ^ 2 ≤
            F * m ^ N * (Ω₁ i y) ![z,J₀ z] := by
  obtain ⟨j,φ,hφ⟩ := pair_path τ hx
  have he := hφ.self_of_nhds
  by_cases hz : (sectionAt hr u).coord j (φ x) = 0
  · obtain ⟨A,hA,hv⟩ := lift_bound (he.1.of_le (by simp)) he.2.2.1
    obtain ⟨Y,δ,C,D,_,_,hδ,hC,hD,_,_,hY⟩ :=
      Surface.Realizable.waist_local_exp hr j he.2.1 u L hL hM hz ε N
    have h₀' : τ.symm 0 ≠ 0 := fun h => h₀ ((congrArg τ h.symm).trans (τ.apply_symm_apply 0))
    have h₁' : τ.symm t.succ ≠ 0 :=
      fun h => h₁ ((congrArg τ h.symm).trans (τ.apply_symm_apply t.succ))
    obtain ⟨B,hB,hβ⟩ := many_angle_bound hr τ.symm he.2.1 u t K ε h₀' h₁' hz
    obtain ⟨k,ψ,hψ⟩ := pair_path τ.symm he.2.1
    have hb := L.positive
    refine ⟨min δ (b / 2),B * C,A * C,D,by positivity,by positivity,by positivity,hD,?_⟩
    filter_upwards [hφ,hv,he.1.continuousAt.eventually hY,
      he.1.continuousAt.eventually hβ,he.1.continuousAt.eventually hψ] with y hy hw hy' hβ' hψ'
    intro hi m hm
    have hj := pair_interior hy hi
    have hq : m = L.moment j (φ y) := (K.pair_germ L hK hL hy hi).self_of_nhds
    obtain ⟨hmδ,hmb⟩ := lt_min_iff.mp
      (show L.moment j (φ y) < min δ (b / 2) by rwa [← hq])
    obtain ⟨hu,_,hy₂,_,_,hy₃⟩ := hy' ⟨hj,hmb⟩ hmδ
    obtain ⟨v,hv⟩ := (LinearEquiv.ofInjectiveEndo (fderiv ℝ φ y).toLinearMap
      hy.2.2.1).surjective (Y (φ y))
    change fderiv ℝ φ y v = Y (φ y) at hv
    refine ⟨v,?_,?_,?_⟩
    · rw [many_round_trip hr τ hi hy hψ' t ε v,hv,hq,mul_assoc]
      exact (hβ' hj k ψ hψ' _ hu).trans (mul_le_mul_of_nonneg_left hy₂ hB.le)
    · rw [hq,mul_assoc]
      exact (hw v).trans (by rw [hv]; exact mul_le_mul_of_nonneg_left hy₂ hA.le)
    intro z
    rw [K.spin_transport L hK hN hL hM hy hi hmb,K.pair_energy L hK hN hL hM hy hi,
      hv,hq]
    exact hy₃ _
  let F := actualWPStableFN g (n + 1) h₂ 0 (fun _ => le_rfl)
  obtain ⟨r,hp,hh⟩ := away_pair hr (sectionFN F L.waist) L.O L.J L.reads j he.2.1 u hz
  refine ⟨r,1,1,1,hp,one_pos,one_pos,one_pos,?_⟩
  have ht := he.1.continuousAt.eventually (eventually_nhdsWithin_iff.mp hh)
  filter_upwards [ht,hφ] with y hy hy' hi m hm
  have hj := pair_interior hy' hi
  have hq : m = L.moment j (φ y) := (K.pair_germ L hK hL hy' hi).self_of_nhds
  exact False.elim (hm.not_ge (hq.symm ▸ (show r ≤ L.moment j (φ y) from hy hj.2)))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
