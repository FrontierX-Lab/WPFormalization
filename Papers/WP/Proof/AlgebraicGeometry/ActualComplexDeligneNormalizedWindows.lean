import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalSymbol

/-! Recover the window interface on the original, unmodified complex atlas.
Only existence of split divisors is needed on neighbouring fibres. -/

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

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

structure NormalWindow (k : DetFrames P) (i : Index Y) where
  domain : Set (Model d)
  isOpen : IsOpen domain
  inside : domain ⊆ (P i).coordinates.domain
  u : ℕ
  v : ℕ
  coeff : Model d → ℂ
  analytic : AnalyticOnNhd ℂ coeff domain
  solution : ∀ y, y ∈ domain →
    Resolved ((k i).read ((P i).coordinates.point y)) u v (coeff y)

def NormalWindow.window (A : NormalWindow k i) : Window k i where
  domain := A.domain
  isOpen := A.isOpen
  inside := A.inside
  u := A.u
  v := A.v
  data y hy := (A.solution y hy).norm.data
  coeff := A.coeff
  value y hy := (A.solution y hy).adjust
  analytic := A.analytic

theorem normal_window {R : Type} [CommRing R] (hx : x ∈ (P i).coordinates.domain)
    (A : Symbol.Germ R (k i) (P i).coordinates x)
    (hs : ∀ᶠ y in 𝓝 x, A.Splits y) :
    ∃ W : NormalWindow k i, x ∈ W.domain := by
  have h := ((P i).coordinates.isOpen.eventually_mem hx).and (A.neighbourhood.and hs)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  have he (y) (hy : y ∈ U) := (hu hy).2.1
  refine ⟨⟨U,ho,fun y hy => (hu hy).1,A.seed.pair.C.count,A.seed.pair.Q.count,
    A.value,fun y hy => (he y hy).2.2.1,?_⟩,hx⟩
  intro y hy
  exact Classical.choice (A.resolved (hu hy).2.2 (he y hy).2.1 (he y hy).1)

structure NormalWindows (k : DetFrames P) where
  patch : ∀ i x, x ∈ (P i).coordinates.domain → NormalWindow k i
  contains : ∀ i x hx, x ∈ (patch i x hx).domain

def NormalWindows.windows (A : NormalWindows k) : Windows k where
  patch i x hx := (A.patch i x hx).window
  contains := A.contains

theorem normalized_windows (hr : 2 < 2 * g + n)
    (hs : ∀ i x, x ∈ (P i).coordinates.domain →
      ∀ {R : Type} [CommRing R] (A : Symbol.Germ R (k i) (P i).coordinates x),
        A.Splits x → ∀ᶠ y in 𝓝 x, A.Splits y) : Nonempty (NormalWindows k) := by
  have e (i) (x) (hx : x ∈ (P i).coordinates.domain) :
      ∃ W : NormalWindow k i, x ∈ W.domain := by
    let _ := (P i).affine
    obtain ⟨R,hR,⟨A⟩⟩ := exists_germ (k i) hr hx
    exact normal_window hx A (hs i x hx A (A.splits_centre hr))
  choose F hF using e
  exact ⟨⟨F,hF⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
