import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskBumpTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskRelativeUnity

/-! An actual relative partition of unity from moving disk coordinates. -/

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

theorem transport (l : Fin S.size) {z : ℂ} (hz : z ∈ (D).small.overlap (B).small) :
    T.weight i l =ᶠ[𝓝 (x,z)] T.weight j l ∘ (T.shift i j).F := by
  let t := (D).transfer B z
  have h := (expand i j hz).1
  have ht : t ∈ ball (0 : ℂ) (B).small.r := by
    rw [show t = _ from (expand i j hz).2]
    exact ((D).small.moves (B).small hz).1
  have hc : Tendsto (T.shift i j).F (𝓝 (x,z)) (𝓝 (x,t)) := by
    rw [show (x,t) = _ from (T.shift_at i j h).symm]
    exact ((T.shift i j).smooth z (by rw [T.central]; exact h)).self_of_nhds.continuousAt
  refine (T.on_small i l hz.1).trans (EventuallyEq.trans ?_
    ((T.on_small j l ht).comp_tendsto hc).symm)
  filter_upwards [eventually_all.mpr (fun a => T.cutoff_transport i j a hz)] with p hp
  simp only [Function.comp_apply,ratio,total,hp]

def relativeCover : Relative.Cover (Fin S.size) J x where
  weight := T.weight
  smooth := T.smooth
  compact i := T.compact i i
  unity i _ := T.unity i
  change := T.smallShift
  left i j _ := T.inside i j
  right i j _ := T.inside j i
  move i j _ hz := ⟨(T.transport i j j hz).eq_of_nhds,T.transport i j i hz⟩
end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
