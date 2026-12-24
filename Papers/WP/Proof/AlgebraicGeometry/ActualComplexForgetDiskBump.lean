import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMoving

/-! Moving cutoffs vanish near points outside the active overlap. -/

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


def cutoff (p : E × ℂ) :=
  (S.exists_trim i j).choose p.2 * (B).bump ((T.shift i j).F p).2

theorem active {z : ℂ} (h : z ∈ S.band i j) :
    T.cutoff i j =ᶠ[𝓝 (x,z)] fun y => (B).bump ((T.shift i j).F y).2 := by
  have he := ((S.exists_trim i j).choose_spec.2.2 z h).comp_tendsto
    (continuous_snd.tendsto (x,z))
  filter_upwards [he] with y hy
  rw [cutoff,show (S.exists_trim i j).choose y.2 = 1 from hy,one_mul]

theorem inactive {z : ℂ} (h : ¬ S.margin i j z) :
    T.cutoff i j =ᶠ[𝓝 (x,z)] 0 := by
  by_cases hz : z ∈ (D).overlap B
  · have hv : (D).transfer B z ∉ tsupport (B).bump := by
      rw [(B).bump.tsupport_eq]
      exact fun h' => h ⟨_,h',((D).moves B hz).2⟩
    have hm := (T.shift i j).smooth z (by rw [T.central]; exact hz)
    have hc := hm.self_of_nhds.continuousAt.snd.tendsto
    rw [T.shift_at i j hz] at hc
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hv).comp_tendsto hc] with y hy
    rw [cutoff,show (B).bump ((T.shift i j).F y).2 = 0 from hy,mul_zero]
    rfl
  have hn : z ∉ tsupport (S.exists_trim i j).choose :=
    fun hz' => hz ((S.exists_trim i j).choose_spec.2.1 hz')
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
    (continuous_snd.tendsto (x,z))] with y hy
  rw [cutoff,show (S.exists_trim i j).choose y.2 = 0 from hy,zero_mul]
  rfl

theorem margin_overlap {z : ℂ} (hz : z ∈ ball (0 : ℂ) (D).r)
    (h : S.margin i j z) : z ∈ (D).overlap B := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨hz,t,ball_subset_ball (B).small_lt.le ((B).half_small ht),he⟩

end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
