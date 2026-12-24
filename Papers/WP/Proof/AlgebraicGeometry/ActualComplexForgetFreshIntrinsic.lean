import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshRelative

/-! Naturality of the intrinsic derivative under marked isomorphisms. -/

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


variable {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    {G H : StableMarkedCurveFamily k g (n + 1)}
    (t : k ⟶ C.prestable.curve) (ht : t ≫ C.prestable.projection = 𝟙 _)
    (c : G.prestable.curve ⟶ C.prestable.curve) (hc : G.prestable.marks 0 ≫ c = t)

def intrinsic :
    (Pbk t).obj (K C) ⟶ markedCotangent G 0 :=
  (pointAdjunction C t ht).inv ≫ (Scheme.Modules.pullbackId k).inv.app (conormal t) ≫
    conormalMap t (G.prestable.marks 0) c (𝟙 _) (hc.trans (Category.id_comp _).symm)

theorem intrinsic_iso (l : H.prestable.curve ⟶ C.prestable.curve)
    (hl : H.prestable.marks 0 ≫ l = t)
    (a : G ⟶ H) (ha : a.iso.hom ≫ l = c) :
    intrinsic t ht c hc ≫ (stableMarkedCotangent_iso a 0).hom = intrinsic t ht l hl := by
  have hv : a.iso.inv ≫ c = l := by rw [← ha,Iso.inv_hom_id_assoc]
  rw [intrinsic,intrinsic,Deligne.stable_iso_hom]
  simp only [Category.assoc (obj := (k).Modules),markedCotangent]
  rw [conormal_post,Derivative.align hv]

variable {hr : 2 < 2 * g + n} (B : Lift hr C)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (r : C.prestable.curve)

theorem number_formula (h : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen)
    (he : B.point = t)
    (h' : ⊤ ≤ t ⁻¹ᵁ ((atlas C) r).originalOpen) :
    letI := separated C
    number B s r h = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (Omega.read (atlas C) r t h' (intrinsic t ht B.contract he ≫
        (Deligne.pulledFrame B.A.family B.x 0 s).inv)) := by
  subst t
  have hh : derivative B s = intrinsic B.point ht B.contract rfl ≫
      (Deligne.pulledFrame B.A.family B.x 0 s).inv := by
    rw [← cancel_mono (Deligne.pulledFrame B.A.family B.x 0 s).hom,relative_formula,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  unfold number
  rw [hh]

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
