import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskRelativeWeight

/-! The support of a moving weight stays in the closed overlap along the central fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System


open Pieces.Moving.FibreIntegral Set
variable (S : System F C) (i j : Fin S.size)

local notation "D" => disk S i
local notation "B" => disk S j


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] E) (x : E)


namespace Motion

variable {S J x} (T : S.Motion J x)

variable [FiniteDimensional ℝ E]

theorem within_pad {z : ℂ} (h : (x, z) ∈ tsupport (T.weight i j)) :
    z ∈ closedBall (0 : ℂ) (D).pad.rOut := by
  by_contra hn
  have hv : z ∉ tsupport (D).pad := by rw [(D).pad.tsupport_eq]; exact hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : (x, z) ∉ tsupport (T.weight i j)) h
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hv).comp_tendsto
    (continuous_snd.tendsto (x, z))] with y hy
  rw [weight,show (D).pad y.2 = 0 from hy,zero_mul]
  rfl

theorem margin_of_support {z : ℂ} (h : (x, z) ∈ tsupport (T.weight i j)) :
    S.margin i j z := by
  have hz := T.within_pad i j h
  by_contra hn
  apply (notMem_tsupport_iff_eventuallyEq.mpr _ : (x, z) ∉ tsupport (T.weight i j)) h
  filter_upwards [(T.extension i j).choose_spec.2.2 z hz,T.inactive i j hn] with y hy he
  rw [weight,hy,ratio,show T.cutoff i j y = 0 from he,zero_div,mul_zero]
  rfl

theorem inner {z : ℂ} (h : (x, z) ∈ tsupport (T.weight i i)) :
    z ∈ ball (0 : ℂ) (D).small.r := by
  have hz := T.within_pad i i h
  obtain ⟨t,ht,he⟩ := T.margin_of_support i i h
  have heq := (D).inj (ball_subset_closedBall (closedBall_subset_ball (D).pad_lt hz))
    (ball_subset_closedBall (ball_subset_ball (D).small_lt.le ((D).half_small ht))) he
  rw [heq]
  exact (D).half_small ht

theorem inside {z : ℂ} (h : (x, z) ∈ tsupport (T.weight i i))
    (h' : (x, z) ∈ tsupport (T.weight i j)) : z ∈ (D).small.overlap (B).small :=
  S.margin_small i j (T.inner i h) (T.margin_of_support i j h')
end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
