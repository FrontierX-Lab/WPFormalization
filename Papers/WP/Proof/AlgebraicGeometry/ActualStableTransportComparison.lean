import Papers.WP.Proof.AlgebraicGeometry.ActualStableTransportReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPowerUnitContradiction

/-! A scalar identity follows the actual marked inverse and the two base changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
open WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {V K L : Type} [CommRing V] [CommRing K] [CommRing L] {g n : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of V))

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t
local notation "Z" => Spec (CommRingCat.of L)

private theorem transport_eq {A B C D E : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra K D] [Algebra L E] (f : A →+* B) (g : C →+* D)
    (m : B →+* D) (z : D →+* E) (z' : B →+* E) (u : A →+* E) (v : C →+* E)
    (k : K →+* L)
    (hs : z.comp (algebraMap K D) = (algebraMap L E).comp k)
    (hg : z.comp g = v) (hf : z'.comp f = u) (hm : z.comp m = z')
    (x : A) (y : C) (r : K) (he : g y = r • m (f x)) :
    v y = algebraMap L E (k r) * u x := by
  subst v
  subst u
  subst z'
  have hr := RingHom.congr_fun hs r
  simp only [RingHom.comp_apply] at hr ⊢
  rw [he, Algebra.smul_def, map_mul, hr]

theorem read_comparison (a : U ≅ W) (s : Z ⟶ (W).prestable.curve)
    {ι : Type} (P : ι → (Z).Opens) (H : Atlas (N G t s) P) (hP : iSup P = ⊤)
    (k : K →+* L) (hs : s ≫ (W).prestable.projection = Spec.map (CommRingCat.ofHom k))
    (x : ringOf F) (y : ringOf G) (r : K)
    (he : pull G t y = r • forward a (pull F t x)) :
    read G P H hP (sourcePoint G t s) (bg G t s) y =
      algebraMap L (readings P H) (k r) *
        read F P H hP (targetPoint F G t a s) (bf F G t a s) x := by
  let m := Iso.refl (N G t s)
  exact transport_eq (K := K) (L := L) (E := readings P H)
    (pull F t) (pull G t) (forward a) (read W P H hP s m)
    (read U P H hP (s ≫ a.inv.iso.hom) (beta F G t a s))
    (read F P H hP (targetPoint F G t a s) (bf F G t a s))
    (read G P H hP (sourcePoint G t s) (bg G t s))
    k (read_scalar W P H hP s m k hs) (read_pull G t P H hP s m)
    (read_pull F t P H hP (s ≫ a.inv.iso.hom) (beta F G t a s))
    (read_forward U W P H hP a s m) x y r he

theorem scalar_image (r : L) :
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom (affineGroundConstantsTop (𝟙 (Z)) r) = r := by
  have h : affineGroundConstantsTop (𝟙 (Z)) ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom =
      𝟙 (CommRingCat.of L) := by
    unfold affineGroundConstantsTop
    simp
  exact ConcreteCategory.congr_hom h r

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
