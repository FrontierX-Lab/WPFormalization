import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricSolution
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindows

/-! Choose normalized windows whose solutions retain the original four
equations over one affine neighbourhood. Each solution carries a geometric
zero divisor for all four cuts, including the auxiliary pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {k : DetFrames P} {i : Index Y} {x : Model d}
    {R : Type} [CommRing R] (A : Symbol.Germ R (k i) (P i).coordinates x)

structure Realizes (W : NormalWindow k i) : Prop where
  regular : ∀ y ∈ W.domain, AnalyticPoints A.point y
  projects : ∀ y ∈ W.domain, A.point y ≫ A.p = (P i).coordinates.point y
  coefficient : W.coeff = A.value
  geometric : ∀ y hy, GeometricSolution _ (W.solution y hy)
  fits : ∀ y hy, Fits A y (W.solution y hy)

theorem window_at (hr : 2 < 2 * g + n) (hx : x ∈ (P i).coordinates.domain) :
    ∃ W : NormalWindow k i, x ∈ W.domain ∧ Realizes A W := by
  have ha : ∀ᶠ y in 𝓝 x, AnalyticPoints A.point y :=
    eventually_eventually_nhds.mpr (show RegularNear _ x from A.regular)
  have h := ((P i).coordinates.isOpen.eventually_mem hx).and
    (ha.and (A.neighbourhood.and ((split_open A hr).and (four_near A))))
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  have he (y) (hy : y ∈ U) := (hu hy).2.2.1
  have hf (y) (hy : y ∈ U) := fitted A (hu hy).2.2.2.1 (hu hy).2.2.2.2
    (he y hy).2.1 (he y hy).1
  choose f hF using hf
  exact ⟨⟨U, ho, fun _ hy => (hu hy).1, A.seed.pair.C.count, A.seed.pair.Q.count,
    A.value, fun y hy => (he y hy).2.2.1, f⟩, hx,
    fun _ hy => (hu hy).2.1, fun y hy => (he y hy).1, rfl,
    fun y hy => (hF y hy).1, fun y hy => (hF y hy).2⟩

def GeometricWindows (W : NormalWindows k) : Prop :=
  ∀ i x hx, ∃ (R : Type) (_ : CommRing R)
    (A : Symbol.Germ R (k i) (P i).coordinates x), Realizes A (W.patch i x hx)

theorem geometric_windows (k : DetFrames P) (hr : 2 < 2 * g + n) :
    ∃ W : NormalWindows k, GeometricWindows W := by
  have h (i : Index Y) (x : Model d) (hx : x ∈ (P i).coordinates.domain) :
      ∃ W : NormalWindow k i, x ∈ W.domain ∧
        ∃ (R : Type) (_ : CommRing R)
          (A : Symbol.Germ R (k i) (P i).coordinates x), Realizes A W := by
    let _ := (P i).affine
    obtain ⟨R,hR,⟨A⟩⟩ := exists_germ (k i) hr hx
    obtain ⟨W,hW,hA⟩ := window_at A hr hx
    exact ⟨W,hW,R,hR,A,hA⟩
  choose f hf using h
  exact ⟨⟨f, fun i x hx => (hf i x hx).1⟩, fun i x hx => (hf i x hx).2⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
