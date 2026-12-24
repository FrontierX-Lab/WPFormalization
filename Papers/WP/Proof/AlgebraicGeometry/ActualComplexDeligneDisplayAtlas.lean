import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayRegion

/-! A single supported display per chart centre suffices. Its value is
smooth by compact support. The fibrewise comparison, with no variation
assumption on the auxiliary divisor, supplies the overlap law. -/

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

open FibreIntegral.Relative.Density

variable {g n d u v r s : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {k : DetFrames P}
    {i j : Index Y} {x y z w : Model d} {c e : ℂ}

structure DisplayAtlas (W : NormalWindows k) where
  region : ∀ i x hx, LocalDisplay (W.patch i x hx) x
  agree : ∀ i j x y hx hy z w hz hw (a : P.curve i z ⟶ P.curve j w),
    (region i x hx).compare (region j y hy) hz hw a

namespace DisplayAtlas

open FibreIntegral.Relative

variable {W : NormalWindows k} (T : DisplayAtlas W)

def small : NormalWindows k where
  patch i x hx := (T.region i x hx).restrict
  contains i x hx := (T.region i x hx).contains

def localized : Localized T.small.windows where
  value i x hx := (T.region i x hx).disk.potential
  smooth i x hx := (T.region i x hx).disk.smooth.contDiffOn
  compare i j x y hx hy z w hz hw a := Meets.related (T.agree i j x y hx hy z w hz hw a)

variable (hx : x ∈ (P i).coordinates.domain)
    {κ : Type} [Fintype κ] {C : Cover κ (Hermitian.J d) x}
    (f : Field C) (R : Curvature C) (t : Field C) (hs : C.Separate f R t)

def symbol (hs : C.Separate f R t) (he : (T.region i x hx).disk = Display.full f R t) :
    FibreIntegral.Relative.Symbol (T.localized.value i x hx) x :=
  (T.region i x hx).disk.symbol f R t hs he

def matched (hs : C.Separate f R t)
    (h : ∀ᶠ z in 𝓝 x, Nonempty
      (Match ((T.region i x hx).disk.slice z) ((Display.full f R t).slice z))) :
    FibreIntegral.Relative.Symbol (T.localized.value i x hx) x :=
  (T.region i x hx).disk.matched f R t hs h

end DisplayAtlas

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
