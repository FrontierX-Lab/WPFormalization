import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeCutoff

/-! Trim a moving overlap beyond the radii used by the reference partition. -/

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


def margin (z : ℂ) : Prop :=
  ∃ t ∈ closedBall (0 : ℂ) (B).bump.rOut, (D).point z = (B).point t

def band : Set ℂ :=
  {z | z ∈ closedBall (0 : ℂ) (D).pad.rOut ∧ S.margin i j z}

theorem margin_small {z : ℂ} (hz : z ∈ ball (0 : ℂ) (D).small.r)
    (h : S.margin i j z) : z ∈ (D).small.overlap (B).small := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨hz,t,(B).half_small ht,he⟩

theorem band_inside : S.band i j ⊆ (D).overlap B := by
  rintro z ⟨hz,t,ht,he⟩
  exact ⟨closedBall_subset_ball (D).pad_lt hz,t,
    ball_subset_ball (B).small_lt.le ((B).half_small ht),he⟩

theorem band_compact : IsCompact (S.band i j) := by
  let _ := C.prestable.proper
  refine (isCompact_closedBall (0 : ℂ) (D).pad.rOut).of_isClosed_subset ?_ (fun _ h => h.1)
  apply isClosed_of_closure_subset
  intro z hz
  have hd : z ∈ closedBall (0 : ℂ) (D).pad.rOut :=
    closure_minimal (s := S.band i j) (fun _ h => h.1) isClosed_closedBall hz
  refine ⟨hd,?_⟩
  by_contra hn
  have he := (D).avoid B (ball_subset_closedBall (closedBall_subset_ball (D).pad_lt hd))
    (isCompact_closedBall (0 : ℂ) (B).bump.rOut)
    ((B).half_small.trans ((ball_subset_ball (B).small_lt.le).trans ball_subset_closedBall))
    (fun t ht eq => hn ⟨t,ht,eq⟩)
  obtain ⟨y,hy,_,t,ht,eq⟩ := mem_closure_iff_nhds.mp hz _ he
  exact hy t ht eq

theorem exists_trim :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ (D).overlap B ∧
      ∀ z ∈ S.band i j, φ =ᶠ[𝓝 z] 1 := by
  obtain ⟨φ,hφ,_,hs,he⟩ := Relative.compact_cutoff (S.band_compact i j)
    ((D).overlap_open B) (S.band_inside i j)
  exact ⟨φ,hφ,hs,he⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
