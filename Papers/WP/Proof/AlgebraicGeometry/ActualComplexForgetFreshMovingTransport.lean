import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshRecenter

/-! Covariance for a moving family evaluated with the same frame and geometric point. -/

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

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase


local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

variable {hr : 2 < 2 * g + n} {R : Type} [CommRing R]
    (C : StableMarkedCurveFamily (aff R) g n) [Smooth C.prestable.projection]
    (z : k ⟶ aff R)
    (B : Lift hr (cartesianStableFamily C z))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
local notation "Z₁" => cartesianStableFamily C z
local notation "d₁" => pullback.fst C.prestable.projection z
local notation "u₁" => B.point ≫ d₁

variable (t : k ⟶ (cartesianStableFamily C z).prestable.curve)
    (ht : t ≫ pullback.snd C.prestable.projection z = 𝟙 _)
    (E : (Scheme.Modules.pullback (t ≫ pullback.fst C.prestable.projection z)).obj
      (actualStableCanonicalModuleLine_arbitraryBase C) ≅ unit k)

variable (D : Lift hr (cartesianStableFamily C z))
    (l : unit D.A.base ≅ markedCotangent D.A.family 0)
theorem transport_centered (hB : B.point = t) (hD : D.point = t)
    (a : B.source ⟶ D.source) (ha : a.iso.hom ≫ D.contract = B.contract) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (markedCotangentTransition a 0 s l).val *
      centered C z B s t ht E hB = centered C z D l t ht E hD := by
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  rw [← Deligne.pulledFrame_span B.A.family D.A.family B.x D.x 0 s l a,mul_comm]
  unfold centered
  rw [← map_mul (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom]
  apply congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  let x := Deligne.pulledFrame B.A.family B.x 0 s
  let y := Deligne.pulledFrame D.A.family D.x 0 l
  let u := intrinsic t ht B.contract hB
  let v := intrinsic t ht D.contract hD
  let w := fibreFrame C z t E
  let e := stableMarkedCotangent_iso a 0
  change unitCoefficient (w.inv ≫ u ≫ x.inv) * unitCoefficient (x.hom ≫ e.hom ≫ y.inv) =
    unitCoefficient (w.inv ≫ v ≫ y.inv)
  rw [← unitCoefficient_comp,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
    ← Category.assoc u,show u ≫ e.hom = v from
      intrinsic_iso t ht B.contract hB D.contract hD a ha]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
