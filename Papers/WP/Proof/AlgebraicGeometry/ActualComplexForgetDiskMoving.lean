import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTrim

/-! Moving changes of relative coordinates, restricted to the smaller reference disks. -/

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


structure Motion where
  shift : Fin S.size → Fin S.size → Relative.Change J x
  central : ∀ i j, (shift i j).coord = (S.disk i).change (S.disk j)
  cocycle : ∀ i j l z, z ∈ (S.disk i).overlap (S.disk j) →
    z ∈ (S.disk i).overlap (S.disk l) →
    (shift i l).F =ᶠ[𝓝 (x,z)] (shift j l).F ∘ (shift i j).F

namespace Motion

variable {S J x} (T : S.Motion J x)

theorem shift_at {z : ℂ} (hz : z ∈ (D).overlap B) :
    (T.shift i j).F (x,z) = (x,(D).transfer B z) := by
  have h : z ∈ (T.shift i j).coord.source := by rw [T.central]; exact hz
  rw [(T.shift i j).fibre z h,T.central]
  rfl

theorem expand {z : ℂ} (hz : z ∈ (D).small.overlap (B).small) :
    z ∈ (D).overlap B ∧ (D).transfer B z = (D).small.transfer (B).small z := by
  obtain ⟨ht,he⟩ := (D).small.moves (B).small hz
  have ha := ball_subset_ball (D).small_lt.le hz.1
  have hb := ball_subset_ball (B).small_lt.le ht
  exact ⟨⟨ha,_,hb,he⟩,(D).transfer_eq B ha hb he⟩

def smallShift : Relative.Change J x where
  coord := (D).small.change (B).small
  F := (T.shift i j).F
  fst := (T.shift i j).fst
  fibre z hz := (T.shift_at i j (expand i j hz).1).trans
    (congrArg (Prod.mk x) (expand i j hz).2)
  hol z hz := ((D).small.transfer_analytic (B).small hz).differentiableAt
  smooth z hz := (T.shift i j).smooth z (by rw [T.central]; exact (expand i j hz).1)
  linear z hz := (T.shift i j).linear z (by rw [T.central]; exact (expand i j hz).1)

end Motion

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
