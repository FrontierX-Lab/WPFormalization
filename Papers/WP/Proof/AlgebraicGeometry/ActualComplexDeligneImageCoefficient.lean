import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSectionAdjoint

/-! The coefficient of a change of trivialization agrees with its original scalar multiplier. -/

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


namespace Omega
open Opposite WP.Geometry.ModuleHomSheaf.Gluing
open Deligne.Coefficients
local notation "P" => Scheme.Modules.pullback
local notation "J" => Scheme.Modules.pullbackPushforwardAdjunction
variable {X T S : Scheme.{0}} {M : X.Modules} {N : T.Modules}
    (f : T ⟶ X) (b : (P f).obj M ≅ N)
    {y : S ⟶ T} {E : (Scheme.Modules.pullback (y ≫ f)).obj M ≅ unit S}
    {B : (Scheme.Modules.pullback y).obj N ≅ unit S}

theorem image_coefficient {I K : Type} (O : I → X.Opens) (F : Frames M O)
    (hO : iSup O = ⊤) (L : K → T.Opens) (G : Frames N L)
    {i : I} {j : K} (hE : Reads (F i) (y ≫ f) E) (hB : Reads (G j) y B)
    {V : T.Opens} (hk : ⊤ ≤ y ⁻¹ᵁ V) (hi : V ≤ f ⁻¹ᵁ O i) (hj : V ≤ L j) :
    unitCoefficient (E.inv ≫ (Scheme.Modules.pullbackComp y f).inv.app M ≫
      (P y).map b.hom ≫ B.hom) =
    y.appLE V ⊤ hk (multiplier O F f b hO L G le_rfl hi hj : Γ(T,V)) := by
  let s := (actualOpenFrameSections (F i) le_rfl).symm 1
  have hs : actualOpenFrameSections (F i) le_rfl s = 1 := LinearEquiv.apply_symm_apply _ _
  have hu := hE.top (F i) ((Scheme.Modules.pullbackComp y f).inv.app M ≫
    (P y).map b.hom ≫ B.hom) le_rfl (hk.trans (y.preimage_mono hi)) s
  rw [hs,map_one ((y ≫ f).appLE _ _ _).hom,one_mul] at hu
  refine hu.symm.trans ((image_restrict f b B.hom s hi hk).trans ?_)
  rw [hB hj,image_read O F f b hO L G le_rfl hi hj s,hs,
    map_one (f.appLE _ _ _).hom,mul_one]
  rfl

end Omega
end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
