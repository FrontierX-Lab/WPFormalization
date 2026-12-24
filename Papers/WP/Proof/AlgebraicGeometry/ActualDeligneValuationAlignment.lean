import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricVanishing

/-! Match powers at a field point while preserving the underlying differential. -/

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
local notation "frame" => actualValuationCanonicalFrame

variable {R L : Type} [CommRing R] [Field L] {g m n r : ℕ}
    {F : StableMarkedCurveFamily (pt R) g m}
    {G : StableMarkedCurveFamily (pt R) g n}
    {H : StableMarkedCurveFamily (pt R) g r}

def Aligned (F : StableMarkedCurveFamily (pt R) g m)
    (G : StableMarkedCurveFamily (pt R) g n)
    (u : pt L ⟶ F.prestable.curve) (s : pt L ⟶ G.prestable.curve)
    (x : ringOf F) (y : ringOf G) : Prop :=
  ∀ {D : (pt L).Modules} (b : (Scheme.Modules.pullback s).obj (line G) ≅ D),
    ∃ a : (Scheme.Modules.pullback u).obj (line F) ≅ D,
      (∀ {V : Type} [CommRing V] [Algebra V L] (γ : Derivation V L L) (τ : Reader D) (c : L),
        Identifies γ τ c F u a → Identifies γ τ c G s b) ∧
      ∀ {ι : Type} (O : ι → (pt L).Opens) (I : Atlas D O) (hO : iSup O = ⊤),
        ValuedPower.read F O I hO u a x = ValuedPower.read G O I hO s b y

theorem Aligned.trans
    {u : pt L ⟶ F.prestable.curve} {v : pt L ⟶ G.prestable.curve}
    {w : pt L ⟶ H.prestable.curve} {x : ringOf F} {y : ringOf G} {z : ringOf H}
    (a : Aligned F G u v x y) (b : Aligned G H v w y z) :
    Aligned F H u w x z := by
  intro D e
  obtain ⟨f,hf,ef⟩ := b e
  obtain ⟨p,hp,ep⟩ := a f
  exact ⟨p,fun γ τ c h => hf γ τ c (hp γ τ c h),fun O I hO => (ep O I hO).trans (ef O I hO)⟩

theorem aligned_forward {G : StableMarkedCurveFamily (pt R) g m}
    (a : F ≅ G) (s : pt L ⟶ G.prestable.curve) (x : ringOf F) :
    Aligned F G (s ≫ a.inv.iso.hom) s x (forward a x) := by
  intro D b
  let f := a.inv.iso.hom
  let e := actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
    (F := F) (H := G) a.inv
  let _ : IsIso f := by unfold f; infer_instance
  refine ⟨composite f e s b,?_,?_⟩
  · intro V _ _ γ τ c h
    exact identifies_comp γ τ c F G f e s b (preserves_familyIso F G a.inv) h
  · intro ι O I hO
    exact (RingHom.congr_fun (read_forward F G O I hO a s b) x).symm

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
