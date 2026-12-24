import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeChartChange

/-! Reindex every sheet over a change of source chart, including isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace FramedCover

open Realization

variable (U : FramedCover) (e : Pieces.Arrow (R₀)) {z : Model d} (hz : z ∈ e.branch.change.source)

local notation "x" => source e hz
local notation "y" => target e hz

def relabel : U.Sheets e.j y ≃ U.Sheets e.i x :=
  Equiv.sigmaCongrRight fun k => ((U.index e.j y k).symm.trans
    (Pieces.precompose (iso e hz) (U.piece k))).trans (U.index e.i x k)

variable (k : Fin U.n) (a : U.Labels e.j (target e hz) k)

def moved : U.Labels e.i x k := ⟨a.1,iso e hz ≫ a.2⟩

theorem relabel_sheet :
    U.relabel e hz (U.sheet e.j y k a) = U.sheet e.i x k (U.moved e hz k a) := by
  change U.sheet e.i x k (U.moved e hz k
    ((U.index e.j y k).symm (U.index e.j y k a))) = _
  rw [Equiv.symm_apply_apply]

theorem all_labels (Q : U.Sheets e.j y → Prop)
    (h : ∀ l b, Q (U.sheet e.j y l b)) : ∀ w, Q w := by
  rintro ⟨l,w⟩
  obtain ⟨b,rfl⟩ := (U.index e.j y l).surjective w
  exact h l b

local notation "l" => sheet U (Pieces.Arrow.j e) y k a
local notation "m" => sheet U (Pieces.Arrow.i e) x k (moved U e hz k a)

def pulled := (U.arrow e.j y l).pull (φ := e.branch.change) (u := z) (change_analytic e hz)

def composed := (change e hz).comp (U.pulled e hz k a)

theorem pulled_point :
    (U.pulled e hz k a).branch z = (targetFrame e hz).point (U.atTarget k a.1) a.2 :=
  U.arrow_point e.j y k a

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
