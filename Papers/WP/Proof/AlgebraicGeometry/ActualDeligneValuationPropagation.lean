import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationAlignment

/-! Pass a common differential and a common scalar readout through two base changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.AlgebraicGeometry.CurveGenus
open ValuedLogarithmic IsLocalRing Opposite
open TensorProduct KaehlerDifferential
open scoped nonZeroDivisors TensorProduct

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

open ValuedPower ArbitraryLogarithmic
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "overLine" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase
local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (pt V) g m)
    (G : StableMarkedCurveFamily (pt V) g n)

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t
local notation "p" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable F)
local notation "q" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G)

variable {L : Type} [Field L] [Algebra V L] [Algebra K L]
    (u : pt L ⟶
      (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K)))).prestable.curve)
    (s : pt L ⟶
      (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K)))).prestable.curve)
    {D : (pt L).Modules}
    (a : (Scheme.Modules.pullback u).obj
      (line (cartesianStableFamily F (Spec.map (CommRingCat.ofHom (algebraMap V K))))) ≅ D)
    (b : (Scheme.Modules.pullback s).obj
      (line (cartesianStableFamily G (Spec.map (CommRingCat.ofHom (algebraMap V K))))) ≅ D)

local notation "fa" => composite (pullback.fst p t) (overLine F t) u a
local notation "gb" => composite (pullback.fst q t) (overLine G t) s b

private theorem read_scaled {K L : Type} [Field K] [Field L]
    {A B C D E : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra K D] [Algebra L E] (f : A →+* B) (g : C →+* D)
    (z : D →+* E) (z' : B →+* E) (u : A →+* E) (v : C →+* E)
    (k : K →+* L)
    (hs : z.comp (algebraMap K D) = (algebraMap L E).comp k)
    (hg : z.comp g = v) (hf : z'.comp f = u)
    (x : A) (y : C) (w : D) (r : K) (hr : z' (f x) = z w) (he : g y = r • w) :
    v y = algebraMap L E (k r) * u x := by
  subst v
  subst u
  have hz := RingHom.congr_fun hs r
  simp only [RingHom.comp_apply] at hz ⊢
  rw [he, Algebra.smul_def, map_mul, hz, hr]

omit [IsDomain V] [ValuationRing V] [Algebra K L] in
private theorem base_up
    (γ : Derivation V L L) (τ : Reader D) (c : L) :
    Identifies γ τ c F (u ≫ pullback.fst p t) fa → Identifies γ τ c U u a := by
  let _ : IsPreimmersion t := IsPreimmersion.of_isLocalization V⁰
  let _ : IsAffineHom (pullback.fst p t) :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom t))
  let _ : FormallyUnramified (pullback.fst p t) :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (FormallyUnramified t))
  exact @identifies_comp L _ D V _ _ γ τ c V K _ _ g m F U (pullback.fst p t)
    _ _ (overLine F t) u a (@preserves_baseChange V _ g m F K _ _)

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] [Algebra K L] in
private theorem base_down
    (γ : Derivation V L L) (τ : Reader D) (c : L) :
    Identifies γ τ c W s b → Identifies γ τ c G (s ≫ pullback.fst q t) gb := by
  let _ : IsAffineHom (pullback.fst q t) :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom t))
  exact @identifies_before L _ D V _ _ γ τ c V K _ _ g n G W (pullback.fst q t)
    _ (overLine G t) s b (@preserves_baseChange V _ g n G K _ _)

omit [IsDomain V] [ValuationRing V] [Algebra K L] in
theorem propagate
    (γ : Derivation V L L) (τ : Reader D) (c : L)
    (h : Identifies γ τ c U u a → Identifies γ τ c W s b) :
    Identifies γ τ c F (u ≫ pullback.fst p t) fa →
      Identifies γ τ c G (s ≫ pullback.fst q t) gb :=
  Function.comp (base_down G s b γ τ c) (Function.comp h (base_up F u a γ τ c))

omit [IsDomain V] [ValuationRing V] [IsFractionRing V K] [Algebra V L] in
theorem scale_read {ι : Type} (O : ι → (pt L).Opens) (I : Atlas D O) (hO : iSup O = ⊤)
    (hs : s ≫ (W).prestable.projection = Spec.algebraMap K L)
    (x : ringOf F) (y : ringOf G) (z : ringOf W) (r : K)
    (hr : ValuedPower.read U O I hO u a (pull F t x) = ValuedPower.read W O I hO s b z)
    (he : pull G t y = r • z) :
    ValuedPower.read G O I hO (s ≫ pullback.fst q t) gb y =
      algebraMap L (readings O I) (algebraMap K L r) *
        ValuedPower.read F O I hO (u ≫ pullback.fst p t) fa x := by
  exact read_scaled (K := K) (L := L) (E := readings O I) (pull F t) (pull G t)
    (ValuedPower.read W O I hO s b) (ValuedPower.read U O I hO u a)
    (ValuedPower.read F O I hO (u ≫ pullback.fst p t) fa)
    (ValuedPower.read G O I hO (s ≫ pullback.fst q t) gb)
    (algebraMap K L) (read_scalar W O I hO s b (algebraMap K L) hs)
    (read_pull G t O I hO s b) (read_pull F t O I hO u a) x y z r hr he

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
